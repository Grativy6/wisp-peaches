// Use VM 0 unchanged, including its original word and four-cell-write interpreter.
// Compile with rustc --edition=2021 --test. The host supplies the two review bits.
include!("wisp.rs");

fn parse_order(text: &str) -> Option<u8> {
    if text.len() != 6 {
        return None;
    }
    let mut seen = 0u8;
    let mut early = 0u8;
    for byte in text.bytes() {
        if !(b'1'..=b'6').contains(&byte) {
            return None;
        }
        let bit = 1 << (byte - b'1');
        if seen & bit != 0 {
            return None;
        }
        if bit == 1 {
            early = seen >> 1;
        }
        seen |= bit;
    }
    (seen == 63).then_some(early)
}

fn audit(text: &str) -> Result<[usize; 4], &'static str> {
    let mut lines = text.lines();
    if lines.next() != Some("order\tblue\tgold") {
        return Err("header");
    }
    let mut keys = std::collections::BTreeSet::new();
    let mut changes = [0; 4];
    for line in lines {
        let mut fields = line.split('\t');
        let key = fields.next().ok_or("key")?;
        let early = parse_order(key).ok_or("bad order")?;
        if !keys.insert(key) {
            return Err("duplicate");
        }
        let mut bit = || match fields.next() {
            Some("0") => Ok(false),
            Some("1") => Ok(true),
            _ => Err("bad bit"),
        };
        let blue = bit()?;
        let gold = bit()?;
        if fields.next().is_some() {
            return Err("extra field");
        }
        // A is bit 0, E is bit 4. Check supplied labels independently against
        // the two four-item tables using the early-set test in basket 43.
        let clear = |masks: [u8; 4]| masks.into_iter().any(|m| early & m == m);
        if blue != clear([19, 12, 22, 24]) || gold != clear([14, 17, 22, 24]) {
            return Err("wrong result for this order");
        }
        let detected = run(WORD, blue, gold).ok_or("unknown program")?;
        let changed_word = run(WORD ^ 1, blue, gold).ok_or("unknown control")?;
        if detected != (blue != gold) || (changed_word != detected) != (!blue && gold) {
            return Err("unexpected machine behavior");
        }
        changes[usize::from(blue) + 2 * usize::from(gold)] += 1;
    }
    if keys.len() != 720 {
        return Err("missing order");
    }
    Ok(changes)
}

#[test]
fn same_score() {
    let text = include_str!("pairs.tsv");
    let [neither, lost, gained, both] = audit(text).unwrap();
    assert_eq!([neither, lost, gained, both], [348, 24, 24, 324]);
    assert_eq!(both + lost, both + gained);

    // Force inputs to agree by sorting the columns independently. Erasing the
    // order labels hides every difference even with the correct program.
    let sorted = (0..720)
        .filter(|&i| run(WORD, i >= neither + gained, i >= neither + lost) == Some(true))
        .count();
    assert_eq!(sorted, 0);
    assert_eq!(audit(&text.replacen("123456", "123465", 1)), Err("duplicate"));
    assert_eq!(audit(&text.replacen("123456", "113456", 1)), Err("bad order"));
    assert_eq!(audit(&text.replacen("123456\t0\t0", "123456\t1\t0", 1)), Err("wrong result for this order"));
    assert_eq!(audit(&text.replacen("123456\t0\t0", "123456\t2\t0", 1)), Err("bad bit"));
    assert_eq!(audit(&text.replacen("123456\t0\t0\n", "", 1)), Err("missing order"));
    let swapped = text.replacen("451236\t1\t0", "451236\t0\t1", 1)
        .replacen("261345\t0\t1", "261345\t1\t0", 1);
    assert_eq!(audit(&swapped), Err("wrong result for this order"));
    println!("Decision basket 43: 720 labeled orders, 48 changes, 24 missed by the control, 0 seen after separate sorting");
}
