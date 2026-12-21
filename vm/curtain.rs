// Wispy PEACHES 04. Use the original interpreter, including rejection
// of noncanonical words. Keep the local word out of the verifier's API.
mod vm {
    #![allow(dead_code)]
    include!("wisp.rs");

    pub(super) fn fixed(word: u32) -> impl Fn(bool, bool) -> Option<bool> {
        move |x, y| run(word, x, y)
    }
}

use std::io::{self, Read};

type Reply = Option<bool>;
const QUESTIONS: [(bool, bool); 4] = [(false, false), (false, true), (true, false), (true, true)];
const MODEL: [Reply; 4] = [Some(false), Some(true), Some(true), Some(false)];

fn inspect(f: &impl Fn(bool, bool) -> Reply) -> [Reply; 4] {
    QUESTIONS.map(|(x, y)| f(x, y))
}

fn checked(word: u32) -> Option<impl Fn(bool, bool) -> Reply> {
    let service = vm::fixed(word);
    (inspect(&service) == MODEL).then_some(service)
}

fn self_test() {
    let mut winners = vec![];
    for word in 0..(1 << 17) {
        if let Some(service) = checked(word) {
            assert_eq!(inspect(&service), MODEL);
            winners.push(word);
        }
    }
    assert_eq!(winners, [76657, 76766, 79105, 79324]);
    assert!(checked(u32::MAX).is_none());
    println!("Curtain: 104976 valid words, 26096 invalid encodings, 4 pass with 0110.");

    for (missing, word) in [229, 76656, 444, 2497].into_iter().enumerate() {
        let mut target = MODEL;
        target[missing] = target[missing].map(|bit| !bit);
        assert_eq!(inspect(&vm::fixed(word)), target);
        assert!(checked(word).is_none());
    }
    let switch = |x, y| {
        let word = if (x, y) == (false, true) { 444 } else { 76656 };
        vm::fixed(word)(x, y)
    };
    assert_eq!(inspect(&switch), MODEL);
    assert_ne!(inspect(&vm::fixed(444)), inspect(&vm::fixed(76656)));
    println!("Each omitted question admits a loser. Two losers switching on 01 give 0110.");
}

fn main() -> std::process::ExitCode {
    // Self-test uses public fixtures only. Normal mode reads one decimal
    // address on stdin and emits a single verdict, even for malformed input.
    if std::env::args().nth(1).as_deref() == Some("--self-test") {
        self_test();
        return std::process::ExitCode::SUCCESS;
    }
    let mut input = String::new();
    let pass = io::stdin().read_to_string(&mut input).is_ok()
        && input.trim().parse::<u32>().ok().and_then(checked).is_some();
    if pass {
        println!("PASS");
        std::process::ExitCode::SUCCESS
    } else {
        println!("FAIL");
        std::process::ExitCode::FAILURE
    }
}
