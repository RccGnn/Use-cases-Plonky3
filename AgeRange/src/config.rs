//! ZKP che verifica che l'età di una persona è compresa in [LOWER, UPPER], SENZA rivelare l'età né la data di nascita.
//!
//! I cosidetti Finite Fields di Plonky3 non ammettono operatori di ordinamento,
//! qundi lower <= n <= upper si realizza scomponendo le due disuguaglianze
//! (lower <= n, n <= upper) e poi si verifica:  
//!     n - lower >= 0   <=>  (n - lower) entra in k bits
//!     upper - n >= 0   <=>  (upper - n) entra in k bits
//!
//! La data di nascita è codificata come un unico intero AAAAMMGG (anno*10000 + mese*100 + giorno),
//! che conserva l'ordine cronologico: età = floor((data corrente - data di nascita) / 10000).
//! I Finite Fields non hanno nemmeno la divisione intera, quindi si verifica:
//!     data corrente - data di nascita = età * 10000 + r,   con 0 <= r <= 9999
//! (r >= 0 <=> r entra in R_BITS bits;  9999 - r >= 0 <=> (9999 - r) entra in R_BITS bits)

use core::borrow::Borrow;

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess}; // AIR = constraint polinomiali
use p3_baby_bear::{
    BABYBEAR_POSEIDON2_HALF_FULL_ROUNDS, BABYBEAR_POSEIDON2_PARTIAL_ROUNDS_16,
    BABYBEAR_POSEIDON2_RC_16_EXTERNAL_FINAL, BABYBEAR_POSEIDON2_RC_16_EXTERNAL_INITIAL,
    BABYBEAR_POSEIDON2_RC_16_INTERNAL, BABYBEAR_S_BOX_DEGREE, BabyBear,
    GenericPoseidon2LinearLayersBabyBear,
}; // FF scelto + le costanti di Poseidon2 per BabyBear
use p3_challenger::{HashChallenger, SerializingChallenger32}; // Fiat-Shamir per la randomicità
use p3_commit::ExtensionMmcs; // Merkle tree
use p3_dft::Radix2DitParallel;
use p3_field::extension::BinomialExtensionField;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_fri::{FriParameters, HidingFriPcs}; // FRI = passa da interattiva a non interattiva
use p3_keccak::Keccak256Hash;
use p3_matrix::dense::RowMajorMatrix; // genera la prova: witness
use p3_merkle_tree::MerkleTreeHidingMmcs;
// Riusato l'AIR di Poseidon2  
use p3_poseidon2::ExternalLayerConstants;
use p3_poseidon2_air::{Poseidon2Air, RoundConstants, generate_trace_rows};
// Builder della STARK
use p3_symmetric::{CompressionFunctionFromHasher, SerializingHasher};
use p3_uni_stark::{StarkConfig, SubAirBuilder}; // SubAirBuilder = per usare un AIR in un altro AIR

use rand::{SeedableRng};
use rand::rngs::{StdRng, SysRng};
use chrono::{Datelike, Utc};
use std::sync::LazyLock;

// ---------------------------------------------------------------------
// 0. COSTANTI E FUNZIONI DI CONFIGURAZIONE 
// ---------------------------------------------------------------------
pub const LOWER: u64 = 18;
pub const UPPER: u64 = 30;

/// Fattore di codifica AAAAMMGG: le ultime 4 cifre (MMGG) stanno sotto l'anno.
/// età = (data corrente - data di nascita) / DATE_SCALE (divisione intera).
pub const DATE_SCALE: u64 = 10000;
/// Bit per rappresentare r e DATE_SCALE - 1 - r (entrambi in [0, 9999]): 2^14 = 16384 > 9999
/// (con 13 bit non basterebbe: 2^13 = 8192).
const R_BITS: usize = 14;

/// Anno "corrente" usato per derivare l'età dall'input dell'utente.
/// E' un valore pubblico. 
// todo!(calcolare da data corrente al momento).
pub static CURRENT_YEAR: LazyLock<u64> = LazyLock::new(|| Utc::now().year() as u64);

/// Data "corrente" codificata come AAAAMMGG (anno*10000 + mese*100 + giorno), in UTC.
/// E' un valore pubblico: è quello che il verifier fornisce come public value.
pub static CURRENT_DATE: LazyLock<u64> = LazyLock::new(|| {
    let oggi = Utc::now();
    oggi.year() as u64 * DATE_SCALE + oggi.month() as u64 * 100 + oggi.day() as u64
});

/// E' necessario che le righe della tabella di AIR siano una potenza di 2.
const TRACE_ROWS: usize = 32;

// Stessi parametri di configurazione Poseidon2 per BabyBear usati da p3-poseidon2-air/examples. ---
const P2_WIDTH: usize = 16;
const P2_SBOX_DEGREE: u64 = BABYBEAR_S_BOX_DEGREE;
const P2_SBOX_REGISTERS: usize = 1;
const P2_HALF_FULL_ROUNDS: usize = BABYBEAR_POSEIDON2_HALF_FULL_ROUNDS;
const P2_PARTIAL_ROUNDS: usize = BABYBEAR_POSEIDON2_PARTIAL_ROUNDS_16;
/// Quanti elementi formano il "commitment" (le prime 8 colonne dell'AIR).
const COMM: usize = 8;

type LinearLayers = GenericPoseidon2LinearLayersBabyBear;
type P2Air = Poseidon2Air<
    BabyBear,
    LinearLayers,
    P2_WIDTH,
    P2_SBOX_DEGREE,
    P2_SBOX_REGISTERS,
    P2_HALF_FULL_ROUNDS,
    P2_PARTIAL_ROUNDS,
>;
type P2Cols<T> = p3_poseidon2_air::Poseidon2Cols<
    T,
    P2_WIDTH,
    P2_SBOX_DEGREE,
    P2_SBOX_REGISTERS,
    P2_HALF_FULL_ROUNDS,
    P2_PARTIAL_ROUNDS,
>;

// GETTER & SETTER


/// Tutti (prover, verifier) devono usare le stesse costanti di BabyBear per assicurare che il confronto
///  tra l'hash calcolato nel RangeAir e quello dall'emittente corrispondano (in caso di età accettabile).
fn poseidon2_round_constants()
-> RoundConstants<BabyBear, P2_WIDTH, P2_HALF_FULL_ROUNDS, P2_PARTIAL_ROUNDS> {
    let external = ExternalLayerConstants::new(
        BABYBEAR_POSEIDON2_RC_16_EXTERNAL_INITIAL.to_vec(),
        BABYBEAR_POSEIDON2_RC_16_EXTERNAL_FINAL.to_vec(),
    );
    RoundConstants::try_from_layers(&external, &BABYBEAR_POSEIDON2_RC_16_INTERNAL)
        .expect("le costanti BabyBear hanno la forma attesa da HALF_FULL_ROUNDS/PARTIAL_ROUNDS")
}

/// Calcola dell commitment dell'emittente (Poseidon2(data_nascita, salt)).
pub fn compute_commitment(birth_date: u64, salt: u64) -> [u64; COMM] {
    let mut state = [BabyBear::ZERO; P2_WIDTH];
    state[0] = BabyBear::from_u64(birth_date);
    state[1] = BabyBear::from_u64(salt);
    let trace = generate_trace_rows::<
        BabyBear,
        LinearLayers,
        P2_WIDTH,
        P2_SBOX_DEGREE,
        P2_SBOX_REGISTERS,
        P2_HALF_FULL_ROUNDS,
        P2_PARTIAL_ROUNDS,
    >(vec![state], &poseidon2_round_constants(), 0);
    let cols: &P2Cols<BabyBear> = trace.values.as_slice().borrow();
    let output = &cols.ending_full_rounds[P2_HALF_FULL_ROUNDS - 1].post;
    core::array::from_fn(|i| output[i].as_canonical_u64())
}

// ---------------------------------------------------------------------
// 1. CIRCUITO AIR 
// ---------------------------------------------------------------------

/// AIR costituito da i limiti dell'età, il numero di bit, il commitment dell'emittente
/// ed il sotto-AIR `poseidon`per la prova dell'emittente (quindi, se n è nel range d'età accettabile,
/// allora la prova generata deve corrispondere a questa).
pub struct RangeAir {
    lower: u64,
    upper: u64,
    num_bits: usize,
    commitment: [u64; COMM],
    poseidon: P2Air,
}

// BaseAir: definisce la forma della tabella. La riga contiene PRIMA le
// colonne di Poseidon2 (che "possiedono" le celle birth_date/salt come
// inputs[0..2]), POI l'età derivata, POI le colonne del range-check,
// POI quelle del resto r della divisione per DATE_SCALE.
impl<F> BaseAir<F> for RangeAir {
    fn width(&self) -> usize {
        RangeAir::width(self)
    }

    // Si dichiara 1 valore pubblico: current_date.
    fn num_public_values(&self) -> usize {
        1
    }
}

// execution trace: i constraint sui polinomi
impl RangeAir {
    pub fn new(lower: u64, upper: u64, commitment: [u64; COMM]) -> Self {
        assert!(lower <= upper);
        let num_bits = (u64::BITS - (upper - lower).leading_zeros()) as usize;
        Self {
            lower,
            upper,
            num_bits: num_bits.max(1),
            commitment,
            poseidon: P2Air::new(poseidon2_round_constants()),
        }
    }

    /// Quante colonne occupa il sotto-circuito di Poseidon2.
    fn poseidon_width(&self) -> usize {
        p3_poseidon2_air::num_cols::<
            P2_WIDTH,
            P2_SBOX_DEGREE,
            P2_SBOX_REGISTERS,
            P2_HALF_FULL_ROUNDS,
            P2_PARTIAL_ROUNDS,
        >()
    }

    /// Layout delle righe:
    /// [ colonne di Poseidon2 | n (età derivata) | n - lower | upper - n | bit0..bit(k-1) | bit(k)..bit(2k-1) | r | DATE_SCALE - 1 - r | bit0..bit(R_BITS-1) | bit(R_BITS)..bit(2*R_BITS-1) ]
    fn width(&self) -> usize {
        self.poseidon_width() + 1 + 2 + 2 * self.num_bits + 2 + 2 * R_BITS
    }
}

// Implementazione dell'AIR.
impl<AB: AirBuilder<F = BabyBear>> Air<AB> for RangeAir {
    fn eval(&self, builder: &mut AB) {
        let p = self.poseidon_width();

        // Regola 1: i vincoli polinomiali del sotto-AIR devono essere soddisfatti
        {
            let mut sub_builder = SubAirBuilder::<AB, P2Air, AB::Var>::new(builder, 0..p);
            self.poseidon.eval(&mut sub_builder);
        }

        // Lettura delle colonne
        let main = builder.main();
        let row = main.current_slice();
        let cols: &P2Cols<AB::Var> = row[..p].borrow();

        // Regola 2: l'output della permutazione (i primi COMM elementi) deve coincidere col commitment pubblico firmato dall'emittente.
        let output = &cols.ending_full_rounds[P2_HALF_FULL_ROUNDS - 1].post;
        for i in 0..COMM {
            builder.assert_eq(output[i], AB::Expr::from_u64(self.commitment[i]));
        }

        // birth_date è inputs[0] di Poseidon2.
        let birth_date = cols.inputs[0];

        // Regola 3: l'età si deriva da un valore PUBBLICO (la data corrente AAAAMMGG) fornito al momento della verifica.
        // Senza divisione intera: current_date - birth_date = age * DATE_SCALE + r  (r = resto).
        let current_date = builder.public_values()[0];
        let age = row[p];
        // r e DATE_SCALE - 1 - r si trovano dopo le colonne del range-check dell'età.
        let r = row[p + 3 + 2 * self.num_bits];
        let r_comp = row[p + 4 + 2 * self.num_bits];
        builder.assert_eq(
            current_date.into() - birth_date.into(),
            age.into() * AB::Expr::from_u64(DATE_SCALE) + r.into(),
        );

        let k = self.num_bits;
        // d_low = n - lower_bound
        let d_low = row[p + 1];
        // d_high = upper_bound - n
        let d_high = row[p + 2];
        // rappresentazione binaria di d_low
        let low_bits = &row[p + 3..p + 3 + k];
        // rappresentazione binaria di d_high
        let high_bits = &row[p + 3 + k..p + 3 + 2 * k];
        // rappresentazione binaria di r
        let r_bits = &row[p + 5 + 2 * k..p + 5 + 2 * k + R_BITS];
        // rappresentazione binaria di r_comp = DATE_SCALE - 1 - r
        let rc_bits = &row[p + 5 + 2 * k + R_BITS..p + 5 + 2 * k + 2 * R_BITS];

        // Regola 4: booleanità (per le rappresentazioni in bit).
        for &b in low_bits.iter().chain(high_bits) {
            builder.assert_bool(b);
        }

        // Regola 5: d_low (d_high) = low_bits (high_bits) in decimale
        let mut low_sum = AB::Expr::ZERO;
        let mut high_sum = AB::Expr::ZERO;
        for i in 0..k {
            let weight = AB::Expr::from_u64(1u64 << i);
            low_sum += low_bits[i].into() * weight.clone();
            high_sum += high_bits[i].into() * weight;
        }
        builder.assert_eq(d_low, low_sum);
        builder.assert_eq(d_high, high_sum);

         // Regola 6: d_low = n - lower
        builder.assert_eq(age, d_low.into() + AB::Expr::from_u64(self.lower));
        // Regola 7: d_high = upper - n
        builder.assert_eq(age.into() + d_high.into(), AB::Expr::from_u64(self.upper));

        // Regola 8: booleanità (per le rappresentazioni in bit di r e r_comp).
        for &b in r_bits.iter().chain(rc_bits) {
            builder.assert_bool(b);
        }

        // Regola 9: r (r_comp) = r_bits (rc_bits) in decimale
        let mut r_sum = AB::Expr::ZERO;
        let mut rc_sum = AB::Expr::ZERO;
        for i in 0..R_BITS {
            let weight = AB::Expr::from_u64(1u64 << i);
            r_sum += r_bits[i].into() * weight.clone();
            rc_sum += rc_bits[i].into() * weight;
        }
        builder.assert_eq(r, r_sum);
        builder.assert_eq(r_comp, rc_sum);

        // Regola 10: r + r_comp = DATE_SCALE - 1, quindi 0 <= r <= DATE_SCALE - 1 (il resto è unico)
        builder.assert_eq(r.into() + r_comp.into(), AB::Expr::from_u64(DATE_SCALE - 1));
    }
}

/// Costruzione della tabella del prover: ogni riga combina la traccia di Poseidon2 (generata
/// con l'età derivata e le colonne del range-check.
pub fn generate_trace(air: &RangeAir, birth_date: u64, salt: u64) -> RowMajorMatrix<BabyBear> {
    generate_trace_with_rows(air, birth_date, salt, TRACE_ROWS)
}

/// Come `generate_trace`, ma con numero di righe scelto dal chiamante (potenza di 2).
/// Le righe sono tutte identiche (padding): il circuito AIR non cambia, cambia solo la
/// dimensione della tabella (utile per testare i parametri FRI).
pub fn generate_trace_with_rows(
    air: &RangeAir,
    birth_date: u64,
    salt: u64,
    trace_rows: usize,
) -> RowMajorMatrix<BabyBear> {
    assert!(trace_rows.is_power_of_two(), "trace_rows deve essere una potenza di 2");
    type F = BabyBear;
    let i = *CURRENT_DATE;
    assert!(
        *CURRENT_DATE >= birth_date,
        "data di nascita {birth_date} nel futuro rispetto alla data corrente = {i}"
    );
    let age = (*CURRENT_DATE - birth_date) / DATE_SCALE;
    let r = (*CURRENT_DATE - birth_date) % DATE_SCALE;
    assert!(
        age >= air.lower && age <= air.upper,
        "impossibile dimostrare {} <= età <= {}: l'affermazione è falsa (età = {age})",
        air.lower,
        air.upper
    );

    let mut state = [F::ZERO; P2_WIDTH];
    state[0] = F::from_u64(birth_date);
    state[1] = F::from_u64(salt);
    let poseidon_trace = generate_trace_rows::<
        F,
        LinearLayers,
        P2_WIDTH,
        P2_SBOX_DEGREE,
        P2_SBOX_REGISTERS,
        P2_HALF_FULL_ROUNDS,
        P2_PARTIAL_ROUNDS,
    >(vec![state; trace_rows], &poseidon2_round_constants(), 0);
    let poseidon_width = air.poseidon_width();

    let d_low = age - air.lower;
    let d_high = air.upper - age;
    let r_comp = DATE_SCALE - 1 - r;
    let mut extra = Vec::with_capacity(1 + 2 + 2 * air.num_bits + 2 + 2 * R_BITS);
    extra.push(F::from_u64(age));
    extra.push(F::from_u64(d_low));
    extra.push(F::from_u64(d_high));
    for i in 0..air.num_bits {
        extra.push(F::from_u64((d_low >> i) & 1));
    }
    for i in 0..air.num_bits {
        extra.push(F::from_u64((d_high >> i) & 1));
    }
    extra.push(F::from_u64(r));
    extra.push(F::from_u64(r_comp));
    for i in 0..R_BITS {
        extra.push(F::from_u64((r >> i) & 1));
    }
    for i in 0..R_BITS {
        extra.push(F::from_u64((r_comp >> i) & 1));
    }

    let row_width = poseidon_width + extra.len();
    let mut values = Vec::with_capacity(trace_rows * row_width);
    for r in 0..trace_rows {
        values.extend_from_slice(&poseidon_trace.values[r * poseidon_width..(r + 1) * poseidon_width]);
        values.extend_from_slice(&extra);
    }
    RowMajorMatrix::new(values, row_width)
}

// ---------------------------------------------------------------------
// 2. CONFIGURAZIONE
// ---------------------------------------------------------------------
pub type Val = BabyBear; // FF (31 bit, veloce)
type Challenge = BinomialExtensionField<Val, 4>; // campo esteso per le sfide casuali

type ByteHash = Keccak256Hash; // hash (byte -> digest da 32 byte)
type FieldHash = SerializingHasher<ByteHash>; // permette a ByteHash di hashare elementi del campo
type Compress = CompressionFunctionFromHasher<ByteHash, 2, 32>; // unisce 2 nodi del Merkle tree
// (la root del Merkle Tree è il commitment)

// Merkle tree che aggiunge 4 valori casuali (salt) a ogni foglia per nascondere i dati.
type ValMmcs = MerkleTreeHidingMmcs<Val, u8, FieldHash, Compress, StdRng, 2, 32, 4>;
type ChallengeMmcs = ExtensionMmcs<Val, Challenge, ValMmcs>;
type Pcs = HidingFriPcs<Val, Radix2DitParallel<Val>, ValMmcs, ChallengeMmcs, StdRng>; // Polinomial Commitment Scheme
type Challenger = SerializingChallenger32<Val, HashChallenger<u8, ByteHash, 32>>;
type MyConfig = StarkConfig<Pcs, Challenge, Challenger>;

/// Seed totalmente casuale (System Randomness o salt), usata per le maschere.
fn os_rng() -> StdRng {
    StdRng::try_from_rng(&mut SysRng).expect("Errore os_rng")
}

pub fn make_config() -> MyConfig {
    let val_mmcs = ValMmcs::new(FieldHash::new(ByteHash {}), Compress::new(ByteHash {}), 0, os_rng());
    let challenge_mmcs = ChallengeMmcs::new(val_mmcs.clone());

    let fri_params = FriParameters::new_testing(challenge_mmcs, 2);

    let pcs = Pcs::new(Radix2DitParallel::default(), val_mmcs, fri_params, 4, os_rng());
    MyConfig::new(pcs, Challenger::from_hasher(vec![], ByteHash {}))
}

/// Come `make_config`, ma con i tre parametri FRI passati dal chiamante (permette di variarli nei test).
/// Gli altri parametri restano fissi: `log_final_poly_len = 2`, `max_log_arity = 1`,
/// nessun PoW sulle fasi di commit e di batching.
#[allow(dead_code)] // usata solo dagli esperimenti in tests/fri_parameters.rs, non da main.rs
pub fn make_config_with(log_blowup: usize, num_queries: usize, query_pow_bits: usize) -> MyConfig {
    let val_mmcs = ValMmcs::new(FieldHash::new(ByteHash {}), Compress::new(ByteHash {}), 0, os_rng());
    let challenge_mmcs = ChallengeMmcs::new(val_mmcs.clone());

    let fri_params = FriParameters {
        log_blowup,
        log_final_poly_len: 2,
        max_log_arity: 1,
        num_queries,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: query_pow_bits,
        mmcs: challenge_mmcs,
    };

    let pcs = Pcs::new(Radix2DitParallel::default(), val_mmcs, fri_params, 4, os_rng());
    MyConfig::new(pcs, Challenger::from_hasher(vec![], ByteHash {}))
}