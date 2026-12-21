// WISP VM 0. A u32 holds the 17-bit code. Only three bits of the
// working byte are cells. Program, controller and host memory are extra.
const SOURCES: [(u8, u8); 6] = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)];
const WORD: u32 = 76_657;

fn decode(mut word: u32) -> Option<[u8; 4]> {
    let mut digits = [0; 4];
    for d in digits.iter_mut().rev() {
        *d = (word % 18) as u8;
        word /= 18;
    }
    (word == 0).then_some(digits)
}

fn run(word: u32, x: bool, y: bool) -> Option<bool> {
    observe(word, x, y, |_, _| {})
}

// Optional read-only trace. The observer sees a digit and the post-write byte.
// It cannot feed data back into the next VM instruction.
fn observe(word: u32, x: bool, y: bool, mut record: impl FnMut(u8, u8)) -> Option<bool> {
    let mut cells = u8::from(x) | (u8::from(y) << 1);
    for digit in decode(word)? {
        let dst = digit / 6;
        let (lhs, rhs) = SOURCES[usize::from(digit % 6)];
        let result = 1 ^ ((cells >> lhs) & (cells >> rhs) & 1);
        cells = (cells & !(1 << dst)) | (result << dst);
        record(digit, cells);
    }
    Some(cells & 4 != 0)
}

fn main() {
    assert_eq!(decode(WORD), Some([13, 2, 10, 13]));
    let mut accepted = 0;
    for word in 0..(1 << 17) {
        match decode(word) {
            Some(ds) => {
                assert_eq!(ds.iter().fold(0u32, |n, &d| n * 18 + u32::from(d)), word);
                accepted += 1;
            }
            None => assert!(word >= 18u32.pow(4)),
        }
    }
    assert_eq!(accepted, 104_976);
    assert_eq!(run(104_976, false, false), None);
    let mut differences = vec![];
    for x in [false, true] {
        for y in [false, true] {
            let answer = run(WORD, x, y).unwrap();
            assert_eq!(answer, x ^ y);
            if run(WORD ^ 1, x, y).unwrap() != answer {
                differences.push((x, y));
            }
            println!("{}{} -> {}", u8::from(x), u8::from(y), u8::from(answer));
        }
    }
    assert_eq!(differences, [(false, true)]);
    println!("104976 valid codes, 26096 rejected. Low-bit mutation caught on 01.");
}

// Deliberately run all four inputs for every canonical address. This
// census uses the original interpreter without the Lean prefix shortcut.
#[test]
fn winning_programs() {
    let mut winners = Vec::new();
    let mut calls = 0;
    for word in 0..18u32.pow(4) {
        let mut correct = true;
        for x in [false, true] {
            for y in [false, true] {
                correct &= run(word, x, y).expect("canonical word") == (x ^ y);
                calls += 1;
            }
        }
        if correct {
            winners.push(word);
        }
    }
    assert_eq!(calls, 419_904);
    assert_eq!(winners, [76_657, 76_766, 79_105, 79_324]);
    println!("Rust winners {winners:?} in {calls} runs");
}

#[cfg(test)]
mod history;
