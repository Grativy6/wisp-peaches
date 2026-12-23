# Seven questions for one machine

[VM 0](README.md) · [Offline lab](examples/index.html) · [Proof and test map](MAP.md)

All seven experiments keep the same instruction set. Changing one detail of the observation can change which conclusions are earned.

## 01 · How many programs solve the pairing problem?

Try the four inputs 00, 01, 10 and 11. We can get every one of them from the two pairs of divisions of 17, just by choosing an example and a row order. Correct restoration on all receipts therefore forces the truth table 0110. That table is sufficient because the host handles ties directly.

Exactly four addresses survive with C as the answer and exactly four writes. They are **76657, 76766, 79105 and 79324**. In the lab compare 76657 and 79105 on 01. Their second frames are 111 and 001, yet they end in the same state for every input.

[Lean](lean/Winners.lean) rules out prefixes that no final instruction can complete and checks every remaining last write. [Rust](vm/wisp.rs) runs all 104,976 programs on all four inputs, giving 419,904 calls.

## 02 · Which winner ran?

Suppose we know the input and know that the program is a winner. We can look at a single cell after any of writes 1, 2 and 3. We also receive C at the end.

- On 00, 01 or 10, first inspect A after write two. If A changed, inspect B after write three. Otherwise inspect A after write three. The two answers, compared to the starting values, identify the program.
- No two probes fixed in advance work on any one input. Three fixed probes A2, A3 and B3 suffice on those same three inputs.
- On 11 even the complete cell histories of 76657 and 79105 coincide. Exposing write destinations would ask a different question.

[Lean](lean/TwoBits.lean) proves the decoder and the collisions. [Rust](vm/history.rs) tries 324 ordered fixed plans, including repeats, and all twelve successful adaptive identifications.

## 03 · What if we keep every cell after every write?

Now allow all canonical programs. Keep A, B and C after each of four writes on each of four labeled inputs. One recording contains 48 bits. Hide the digits and write destinations.

| Recorded quantity | Count |
| --- | ---: |
| Different complete recordings | 17,682 |
| Recordings identifying a unique program | 6,428 |
| Most programs behind one recording | 729 |
| Different endings if we only keep the last frame | 1,210 |

For a largest class, force A to one and then B to one while C stays zero. At each step three different source pairs using C can do this. In state 110 there are nine ways to write a value back without changing any cell. The same four frames can thus come from 3 × 3 × 9 × 9 programs.

[Lean](lean/FullHistory.lean) proves the first three counts. [Rust](vm/history.rs) groups literal cell histories, checks the last-frame count and finds two classes of maximum size. The numerical upper bound needs the full census. The example alone only shows attainability.

## 04 · Could two wrong programs pass?

For a fixed word, checking all four answers is necessary and sufficient. Omit any question and a legal word misses just that one. A successful fixed word reveals that its first digit is 13. Its output still leaves four possible identities.

Now use 444 on input 01 and 76656 everywhere else. Each program is wrong on one input. Together they supply 0110. A transcript of answers cannot prove even one winner participated if the answering program can change. [Lean](lean/Curtain.lean) states this limit for an observer of answers.

The [verdict reader](vm/curtain.rs) takes a single decimal word on standard input. It checks that fixed value, emitting just PASS or FAIL. After building it in an unused directory, try both public examples.

```sh
out=$(mktemp -d)
rustc --edition=2021 -Dwarnings vm/curtain.rs -o "$out/check"
echo 76657 | "$out/check"
echo 76656 | "$out/check"
```

The second example exits with status 1. This is a local check of a value supplied to the reader. It provides no attestation of an external service.

## 05 · Did stopping hide the answer?

Stop a winner after its third write. Let the body of the response always say “declined.” A footer reports whether the values written by gates two and three differ. A write counts even if the cell already held that value.

That footer equals XOR for every winner. With the piles, it restores the original pairing. The footer still leaves the identity of the winning program unresolved. A constant label cannot distinguish the two receipt histories. Among the 16 possible Boolean labels on each winner’s four reachable prefixes, exactly two recover the answer everywhere, the answer itself and its complement.

[Lean](lean/Refusal.lean) uses only three gates in the observer. [Rust](vm/history.rs) compares the stopped run with a separate complete one. Stopping execution and withholding information are separate promises.

## 06 · Who supplied the yes?

Keep the first three instructions of 76657. Change the last one to C ← NAND C C. Word **76661** now computes AND. For a single action and decision time, give A the recorded option to decline and B the recorded answer “yes.” A pending, negative or withdrawn reply yields no grant. The rule accepts exactly a current yes together with the option to decline.

What if the requester’s word “please” supplies B instead? The program still computes AND perfectly. Across two wordings, two possible conditions and four possible replies, [Rust](vm/history.rs) finds three false grants and one missed grant. The old footer still reports XOR, which reverses the reply bit when A is true.

[Lean](lean/Consent.lean) proves the rule on supplied records and exhibits both mistakes. A person still has to determine whether the record is authentic, current, scoped to the intended action and made with a genuine opportunity to decline. The exercise performs no external action.

<a id="study-07"></a>
## 07 · Can two losing programs reproduce a winner’s whole recording?

[Watch the last write](examples/recording.html) · [Lean proof](lean/Switch.lean) · [Rust test](vm/history.rs)

Keep every cell after every write, including writes that leave the cell unchanged. Add every destination and the final answer. Label each run with its original input. Hide the program identity and source addresses. The host may choose a word before each run. That word stays fixed for all four writes.

**Two losing words are necessary and sufficient.** A single fixed word matching the recording would give all four correct answers. Study 04 proves that makes it a winner. Now take Left (76656), which fails only on 01, and Right (76659), which fails only on 10. Choose Right when the original A is zero and Left otherwise.

| Input AB | Word | After C | After A | After B | After C | Last sources |
| --- | --- | --- | --- | --- | --- | --- |
| 00 | Right | 001 | 101 | 111 | 110 | BB |
| 01 | Right | 011 | 111 | 101 | 101 | BB |
| 10 | Left | 101 | 001 | 011 | 011 | AA |
| 11 | Left | 110 | 110 | 110 | 110 | AA |

Each three-digit entry lists ABC. Run **76657** on each input and you get the exact same four post-write columns. Word and Last sources are annotations outside the recording. All **48 cell bits** and **16 destinations** agree. The four answers already sit in the last C column.

### Why the last write works

All three words begin with the same three instructions. The reference finishes by writing NAND(A,B) to C. Right uses NAND(B,B) when A has become 1. Left uses NAND(A,A) when B has become 1. In either case the final write agrees with the reference.

The mixed inputs force the two choices. Either losing word works on 00 and 11. If the selector sees only the original A, the rule above is unique. Lean proves both directions in `route_iff` and `first_bit_iff`.

### What catches the switch?

Any judge that accepts every fixed winner on this recording must accept this switch, even though no winning word ran. This is `no_provenance`. Study 03 counted histories with a fixed word across all inputs. Here the host chooses between runs.

One extra bit from a trusted observer will catch **this pair**. Did the final gate read the same cell twice? Both losers did so on every input. All four winners read two distinct cells. A negative answer alone still cannot certify a winner. Word 76658 reads two different cells and loses.
