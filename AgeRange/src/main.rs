mod config;
mod date_of_birth_check;
// Importa tutto da config.rs
use config::*;
// impoerta solo prompt_date_of_birth
use date_of_birth_check::prompt_date_of_birth;

use std::io;
use std::time::Instant;

use p3_field::PrimeCharacteristicRing;
use p3_uni_stark::{prove, verify};

use rand::{RngExt, SeedableRng};
use rand::rngs::{StdRng, SysRng};

// Import necessari per il logging (tracing)
use tracing_forest::ForestLayer;
use tracing_subscriber::{EnvFilter, Registry, layer::SubscriberExt, util::SubscriberInitExt};

// ----------------------------------------------------------------------------------
// 3. PROVA EFFETTIVA: richiedi il witness (segreto), genera la prova e verificala   
// ----------------------------------------------------------------------------------
/// Chiede la data di nascita completa (giorno, mese, anno), già validata da `DateOfBirth`,
/// e restituisce la data di nascita codificata AAAAMMGG: il valore che entra nel circuito.
/// Se l'età risultante è fuori da [LOWER, UPPER] non esiste una prova valida: si richiede la data.
fn read_secret() -> u64 {
    let current_year = *CURRENT_YEAR;
    let current_date = *CURRENT_DATE;
    // età <= UPPER <=> data di nascita > min_birth_date (estremo escluso); età >= LOWER <=> data <= max_birth_date
    let min_birth_date = current_date - (UPPER + 1) * DATE_SCALE;
    let max_birth_date = current_date - LOWER * DATE_SCALE;
    println!(
        "Per ottenere una prova l'età deve essere tra {LOWER} e {UPPER} (data di nascita AAAAMMGG dopo {min_birth_date} e fino a {max_birth_date})."
    );

    let mut input = io::stdin().lock();
    let mut output = io::stdout();
    loop {
        let date_of_birth = prompt_date_of_birth(&mut input, &mut output, current_year).unwrap_or_else(|error| {
            eprintln!("Lettura della data di nascita fallita: {error}");
            std::process::exit(1);
        });
        let birth_date = date_of_birth.encoded();

        if (min_birth_date + 1..=max_birth_date).contains(&birth_date) {
            println!("Data di nascita acquisita: {date_of_birth}.");
            return birth_date;
        }
        let age = current_date.saturating_sub(birth_date) / DATE_SCALE;
        println!("data {date_of_birth} -> età {age}, fuori da [{LOWER}, {UPPER}]: non esiste una prova valida, riprova.");
    }
}

fn main() {
    // Logger di tracing_forest
    Registry::default()
        .with(EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new("info")))
        .with(ForestLayer::default())
        .init();

    let birth_date = read_secret();

    // Istanziazionde del commitment dell'emittente
    let salt: u64 = StdRng::try_from_rng(&mut SysRng).expect("Errore generazione salt!").random();
    let commitment = compute_commitment(birth_date, salt);
    println!("(emittente) commitment pubblico Poseidon2(birth_date, salt) calcolato.");

    println!("Prover: conosco una data di nascita per cui {LOWER} <= età <= {UPPER} (data e salt restano segreti).");

    let air = RangeAir::new(LOWER, UPPER, commitment);
    let config = make_config();
    let trace = generate_trace(&air, birth_date, salt);
    // *** L'unico valore pubblico: la data corrente (AAAAMMGG), nota a chiunque verifichi. ***
    let public_values: Vec<Val> = vec![Val::from_u64(*CURRENT_DATE)];

    // PROVER: table -> commit (Merkle) -> random challenges -> FRI -> proof
    let t0 = Instant::now();
    let proof = prove(&config, &air, trace, &public_values).expect("generazione della prova fallita");
    println!("Prova generata in {:?}", t0.elapsed());

    let bytes = postcard::to_allocvec(&proof).expect("serializzazione fallita!");
    println!("Proof size: {} bytes", bytes.len());

    // VERIFIER: accede solo a config, AIR, proof, e ai valori pubblici
    // (commitment incluso nell'AIR, CURRENT_DATE in public_values).
    let t1 = Instant::now();
    let i = *CURRENT_DATE;
    match verify(&config, &air, &proof, &public_values) {
        Ok(()) => println!(
            "Verifier: PROVA VALIDA in {:?}. {LOWER} <= età <= {UPPER} confermato (data corrente = {i}).",
            t1.elapsed()
        ),
        Err(e) => println!("Verifier: PROOF INVALID ({e:?})"),
    }
}