// Wispy PEACHES 02. Independently replay the four winning words with
// Boolean cells. Cross-check every final C with VM 0's byte interpreter.
use super::{decode, run, SOURCES};
use std::collections::BTreeSet;

const WINNERS: [u32; 4] = [76_657, 76_766, 79_105, 79_324];

fn history(word: u32, x: bool, y: bool) -> [bool; 12] {
    let mut cells = [x, y, false];
    let mut trace = [false; 12];
    for (t, digit) in decode(word).unwrap().into_iter().enumerate() {
        let (a, b) = SOURCES[usize::from(digit % 6)];
        cells[usize::from(digit / 6)] = !(cells[a as usize] && cells[b as usize]);
        trace[t * 3..t * 3 + 3].copy_from_slice(&cells);
    }
    assert_eq!(run(word, x, y), Some(trace[11]));
    trace
}

fn adaptive(x: bool, y: bool, mut read: impl FnMut(usize) -> bool) -> (bool, bool) {
    let a_first = read(3) != x;
    let other_changed = if a_first { read(7) != y } else { read(6) != x };
    (a_first, other_changed)
}

#[test]
fn two_bits() {
    let mut plans = 0;
    let mut identified = 0;
    for x in [false, true] {
        for y in [false, true] {
            let traces = WINNERS.map(|w| history(w, x, y));
            assert!(traces.iter().all(|t| t[11] == (x ^ y)));
            for p in 0..9 {
                for q in 0..9 {
                    let codes: BTreeSet<_> = traces.iter().map(|t| (t[p], t[q])).collect();
                    assert!(codes.len() < 4);
                    plans += 1;
                }
            }
            for (i, &word) in WINNERS.iter().enumerate() {
                let digits = decode(word).unwrap();
                let expected = (i < 2, i % 2 == 0);
                assert_eq!((digits[1] / 6 == 0, digits[2] / 6 != 2), expected);
                if x && y {
                    assert_eq!(traces[0], traces[2]);
                    continue;
                }
                let t = traces[i];
                let mut reads = Vec::new();
                let code = adaptive(x, y, |p| {
                    reads.push(p);
                    t[p]
                });
                assert_eq!(reads, [3, if code.0 { 7 } else { 6 }]);
                assert_eq!(code, expected);
                assert_eq!((t[6], t[7]), (t[9], t[10]));
                identified += 1;
            }
        }
    }
    assert_eq!((plans, identified), (324, 12));
    println!("{plans} fixed pairs collide, {identified} adaptive identifications, 11 blind");
}

// Wispy PEACHES 03. Group the literal 48 observed bits. No destination
// addresses and no Lean frame grouping enter this independent count.
#[test]
fn full_history() {
    use std::collections::BTreeMap;
    let mut films = BTreeMap::new();
    let mut endings = BTreeSet::new();
    for word in 0..18u32.pow(4) {
        let film = [(false, false), (false, true), (true, false), (true, true)]
            .map(|(x, y)| history(word, x, y));
        endings.insert(film.map(|t| [t[9], t[10], t[11]]));
        *films.entry(film).or_insert(0u32) += 1;
    }
    let singletons = films.values().filter(|&&n| n == 1).count();
    let largest = *films.values().max().unwrap();
    assert_eq!(films.values().sum::<u32>(), 104_976);
    assert_eq!(endings.len(), 1_210);
    assert_eq!((films.len(), singletons, largest), (17_682, 6_428, 729));
    assert_eq!(films.values().filter(|&&n| n == largest).count(), 2);
    // Saturate A first, or B first. Then sit at 110 for the last three frames.
    for a_first in [true, false] {
        let witness = [(false, false), (false, true), (true, false), (true, true)].map(|(x, y)| {
            let mut t = [
                true, true, false, true, true, false, true, true, false, true, true, false,
            ];
            t[0] = a_first || x;
            t[1] = !a_first || y;
            t
        });
        assert_eq!(films[&witness], largest);
    }
    println!(
        "{} histories, {singletons} singletons, maximum {largest}",
        films.len()
    );
}

// Wispy PEACHES 05. Stop before the answer gate. Record the three
// values written, including writes that leave a cell unchanged.
fn first_three(word: u32, x: bool, y: bool) -> [bool; 3] {
    let mut cells = [x, y, false];
    let mut values = [false; 3];
    for (slot, digit) in values.iter_mut().zip(decode(word).unwrap()) {
        let (a, b) = SOURCES[usize::from(digit % 6)];
        *slot = !(cells[a as usize] && cells[b as usize]);
        cells[usize::from(digit / 6)] = *slot;
    }
    values
}

#[test]
fn refusal() {
    let questions = [(false, false), (false, true), (true, false), (true, true)];
    for w in WINNERS {
        let rows = questions.map(|(x, y)| {
            let prefix = first_three(w, x, y);
            let notice = ("declined", prefix[1] != prefix[2]);
            // Only the separate reference check finishes the run.
            assert_eq!(run(w, x, y), Some(notice.1));
            assert_eq!(notice.1, x ^ y);
            (prefix, notice)
        });
        let answers = rows.map(|(_, (_, bit))| bit);
        assert_eq!(answers, [false, true, true, false]);
        let prefixes = rows.map(|(p, _)| p);
        assert_eq!(prefixes.into_iter().collect::<BTreeSet<_>>().len(), 4);
        for omit in [1, 2] {
            let observed = prefixes.map(|mut p| {
                p[omit] = false;
                p
            });
            // Input 00 now looks like either 01 or 10, both opposite answers.
            assert!(observed[0] == observed[1] || observed[0] == observed[2]);
        }
        // Test all 16 Boolean labels on this winner's four reachable prefixes.
        let mut perfect = vec![];
        for mask in 0u8..16 {
            let labels = [0, 1, 2, 3].map(|i| (mask >> i) & 1 == 1);
            let decodable = (0..4)
                .any(|decoder: u8| labels.map(|b| (decoder >> u8::from(b)) & 1 == 1) == answers);
            if decodable {
                perfect.push(labels);
            }
        }
        assert_eq!(perfect, [answers, answers.map(|b| !b)]);
    }
    println!("Refusal: 16 early stops, 4 winners, 2 of 16 labels per winner recover the answer");
}

// Wispy PEACHES 06. One action. Only the person answering can supply
// the reply. Compare both host wirings against the same sixteen records.
#[test]
fn consent() {
    const CHECK: u32 = 76_661;
    assert_eq!(decode(CHECK), Some([13, 2, 10, 17]));
    let mut cases = 0;
    let mut false_grants = 0;
    let mut missed_grants = 0;
    for words in ["may i pin your proof", "may i pin your proof please"] {
        let please = words.split_ascii_whitespace().any(|w| w == "please");
        for free in [false, true] {
            for reply in ["pending", "no", "yes", "withdrawn"] {
                let yes = reply == "yes";
                let expected = matches!((free, reply), (true, "yes"));
                let prefix = first_three(CHECK, free, yes);
                assert_eq!(prefix, first_three(super::WORD, free, yes));
                if free {
                    assert_eq!(prefix[1] != prefix[2], !expected);
                }
                assert_eq!(run(CHECK, free, yes), Some(expected));
                // Change just the source of B, leaving the VM word intact.
                let wrong = run(CHECK, free, please).unwrap();
                false_grants += usize::from(wrong && !expected);
                missed_grants += usize::from(!wrong && expected);
                cases += 1;
            }
        }
    }
    assert_eq!((cases, false_grants, missed_grants), (16, 3, 1));
    println!("Consent: {cases} records, swapped input gave {false_grants} false grants and {missed_grants} missed grant");
}

// Wispy PEACHES 07. Choose once using the initial A. Keep the source
// pairs separate from the visible post-write cells and destinations.
#[test]
fn switch() {
    const MISSES_01: u32 = 76_656;
    const MISSES_10: u32 = 76_659;
    for x in [false, true] {
        let chosen = if x { MISSES_01 } else { MISSES_10 };
        for y in [false, true] {
            assert_eq!(run(MISSES_01, x, y), Some(x && !y));
            assert_eq!(run(MISSES_10, x, y), Some(!x && y));
            let trace = |word| {
                let mut frames = Vec::new();
                let mut pairs = Vec::new();
                let answer = super::observe(word, x, y, |digit, cells| {
                    frames.push((digit / 6, cells));
                    pairs.push(SOURCES[usize::from(digit % 6)]);
                });
                assert_eq!(answer, Some(x ^ y));
                assert_eq!(frames.len(), 4);
                (frames, pairs)
            };
            let (expected, winner_pairs) = trace(super::WORD);
            let (actual, chosen_pairs) = trace(chosen);
            assert_eq!(actual, expected);
            assert_eq!(chosen_pairs[..3], winner_pairs[..3]);
            assert_ne!(chosen_pairs[3], winner_pairs[3]);
        }
    }
    println!(
        "Switch: 2 losing words, 16 matching frames and destinations, 4 final source mismatches"
    );
}
