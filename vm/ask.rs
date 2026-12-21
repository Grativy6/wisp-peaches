// Three questions at the same observation boundary. The host sorts, compares
// and joins rows. The VM reads two comparison bits and returns just one bit.
mod vm {
    #![allow(dead_code)]
    include!("wisp.rs");

    pub(super) fn answer(word: u32, x: bool, y: bool) -> Option<bool> {
        run(word, x, y)
    }

    pub(super) fn trace(word: u32, x: bool, y: bool) -> Option<Vec<[u8; 4]>> {
        let mut rows = Vec::new();
        observe(word, x, y, |digit, cells| {
            rows.push([digit, cells & 1, (cells >> 1) & 1, (cells >> 2) & 1]);
        })?;
        Some(rows)
    }
}

use std::process::ExitCode;
type Rows = [(u64, u64); 2];

#[derive(Clone, Copy, Debug, PartialEq)]
struct Piles {
    q: [u64; 2],
    r: [u64; 2],
}

fn piles([(a, x), (b, y)]: Rows) -> Piles {
    Piles {
        q: [a.min(b), a.max(b)],
        r: [x.min(y), x.max(y)],
    }
}

fn total(p: Piles) -> u128 {
    u128::from(p.q[0]) + u128::from(p.q[1])
}

fn tied(p: Piles) -> bool {
    p.q[0] == p.q[1] || p.r[0] == p.r[1]
}

fn join(p: Piles, crossed: bool) -> Rows {
    let i = usize::from(crossed);
    [(p.q[0], p.r[i]), (p.q[1], p.r[1 - i])]
}

// A receiver given piles alone can display both compatible joins.
fn possibilities(p: Piles) -> Vec<Rows> {
    if tied(p) {
        vec![join(p, false)]
    } else {
        vec![join(p, false), join(p, true)]
    }
}

fn checked_pairing(word: u32) -> Result<(), String> {
    for x in [false, true] {
        for y in [false, true] {
            let bit = vm::answer(word, x, y).ok_or("outside 0..104975")?;
            if bit != (x ^ y) {
                return Err(format!(
                    "word {word} fails on {}{}",
                    u8::from(x),
                    u8::from(y)
                ));
            }
        }
    }
    Ok(())
}

fn send(rows: Rows, word: u32) -> Result<Option<bool>, String> {
    let [(a, x), (b, y)] = rows;
    if a == b || x == y {
        return Ok(None);
    }
    checked_pairing(word)?;
    Ok(vm::answer(word, b < a, y < x))
}

fn receive(p: Piles, bit: Option<bool>) -> Result<Rows, String> {
    match (tied(p), bit) {
        (true, None) => Ok(join(p, false)),
        (false, Some(b)) => Ok(join(p, b)),
        (true, Some(_)) => Err("unexpected bit for a tie".into()),
        (false, None) => Err("missing pairing bit".into()),
    }
}

fn demo() {
    let straight = [(1, 1), (2, 3)];
    let crossed = [(1, 3), (2, 1)];
    let p = piles(straight);
    assert_eq!(p, piles(crossed));
    println!("piles          {:?} and {:?}", p.q, p.r);
    println!("quotient sum   {}", total(p));
    println!("pairs alone    collision {:?}", possibilities(p));
    for rows in [straight, crossed] {
        let tag = send(rows, 76657).unwrap();
        println!(
            "with bit {}     {:?}",
            u8::from(tag.unwrap()),
            receive(p, tag).unwrap()
        );
    }
    println!("low-bit flip   {}", checked_pairing(76656).unwrap_err());
}

fn control() {
    // Exhaust the 256 small input pairs. Both the receiver and sum take
    // sorted piles, with no access to the sender's input order.
    for n in 0..256u64 {
        let rows = [(n % 4, (n / 4) % 4), ((n / 16) % 4, n / 64)];
        let mut target = rows;
        target.sort();
        let p = piles(rows);
        assert_eq!(total(p), (rows[0].0 + rows[1].0) as u128);
        let options = possibilities(p);
        assert!(options.contains(&target));
        assert!(options.iter().all(|&r| piles(r) == p));
        assert_eq!(options.len() == 1, tied(p));
        if !tied(p) {
            assert_ne!(options[0], options[1]);
        }
        assert_eq!(receive(p, None).is_ok(), tied(p));
        for word in [76657, 76766, 79105, 79324] {
            let tag = send(rows, word).unwrap();
            assert_eq!(tag.is_none(), tied(p));
            assert_eq!(receive(p, tag), Ok(target));
        }
    }
    assert!(send([(1, 1), (2, 3)], 76656).is_err());
    assert!(receive(piles([(1, 1), (1, 3)]), Some(true)).is_err());
    assert_eq!(
        total(piles([(u64::MAX, 1), (u64::MAX, 2)])),
        2 * u128::from(u64::MAX)
    );
    println!("PASS 256 row pairs, four winners, ties, missing and extra bits, wide sum");
}

fn number(s: &str) -> Result<u64, String> {
    s.parse()
        .map_err(|_| "expected an unsigned 64-bit integer".to_owned())
}

fn execute(args: &[String]) -> Result<(), String> {
    let parts: Vec<_> = args.iter().map(String::as_str).collect();
    let word = |s: &str| {
        s.parse::<u32>()
            .map_err(|_| "expected a decimal program address")
    };
    match parts.as_slice() {
        [] | ["demo"] => demo(),
        ["--test"] => control(),
        ["sum", a, b, x, y] | ["pairs", a, b, x, y] => {
            let p = piles([(number(a)?, number(x)?), (number(b)?, number(y)?)]);
            if parts[0] == "sum" {
                println!("{}", total(p));
            } else {
                let options = possibilities(p);
                let verdict = if options.len() == 1 {
                    "unique"
                } else {
                    "collision"
                };
                println!("{verdict} {options:?}");
            }
        }
        ["send", w, a, x, b, y] => {
            let rows = [(number(a)?, number(x)?), (number(b)?, number(y)?)];
            let tag = send(rows, word(w)?)?;
            let p = piles(rows);
            let label = tag
                .map(|b| u8::from(b).to_string())
                .unwrap_or_else(|| "none".into());
            println!(
                "piles {:?} {:?} bit {label} rows {:?}",
                p.q,
                p.r,
                receive(p, tag)?
            );
        }
        ["trace", w, input] => {
            let (x, y) = match *input {
                "00" => (false, false),
                "01" => (false, true),
                "10" => (true, false),
                "11" => (true, true),
                _ => return Err("use 00, 01, 10 or 11".into()),
            };
            println!(
                "{:?}",
                vm::trace(word(w)?, x, y).ok_or("outside 0..104975")?
            );
        }
        _ => return Err(
            "demo | sum Q1 Q2 R1 R2 | pairs Q1 Q2 R1 R2 | send WORD Q1 R1 Q2 R2 | trace WORD AB"
                .into(),
        ),
    }
    Ok(())
}

fn main() -> ExitCode {
    match execute(&std::env::args().skip(1).collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
