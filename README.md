# WISP PEACHES

**World-Inspected System of Proofs** · [Offline lab](examples/index.html) · [Seven studies](STUDIES.md) · [Source map](MAP.md) · [Checks](#run-the-checks)

What can the next person recover from the evidence you kept? WISP starts with a tiny machine that reads two bits and writes one answer. You can see every instruction, try an incorrect program, and check what the answer actually tells you.

**[07 · Watch the last write](examples/recording.html)** — Two failing programs take turns. Between them they match all 48 recorded cell values and all 16 write destinations of a winner. Open the page locally and check **Show source addresses** to catch them. [Read the argument](STUDIES.md#study-07) · [Lean proof](lean/Switch.lean)

**[One application · The same 348 approvals?](checks/PAIRED-ORDERS.md)** Feed VM 0 the two decisions for each of 720 labeled review orders. It finds 48 changes. A one-bit program change misses 24. Sorting the answers separately hides them all. [Inspect the paired inputs](checks/pairs.tsv) · [Replay both controls](vm/review.rs)

## Try two divisions of 17

Write down the quotient and remainder of each division. Then separate the columns and sort each column on its own.

| Divisors | Original (quotient, remainder) | Sorted quotients | Sorted remainders |
| --- | --- | --- | --- |
| 16 and 7 | (1, 1) and (2, 3) | 1, 2 | 1, 3 |
| 14 and 8 | (1, 3) and (2, 1) | 1, 2 | 1, 3 |

The sum of the quotients is 3 either way. The two rows tell different stories.

Save [examples/index.html](examples/index.html) and open it locally. Switch between **Straight** and **Crossed** while watching the receiver. Then choose **Keep one bit**. Try **Crossed** with the original row order and **Flip the low bit**. The receiver now puts the wrong numbers together. Reverse the original rows and the faulty program gets this one right.

For arbitrary pairs of natural-number rows, **the piles determine the pairing exactly when at least one column has a tie**. We ignore which whole row came first. With a tie, swapping partners leaves the same two rows. Without a tie, match small with small or small with large. Both choices produce the same sorted piles and distinct rows. [Lean checks both directions.](lean/Questions.lean)

## Ask the machine

With a Rust compiler that supports the 2021 edition, build the host from the repository root. Use an unused output path. The example uses a temporary directory in a Unix shell.

```sh
out=$(mktemp -d)
rustc --edition=2021 -Dwarnings vm/ask.rs -o "$out/ask"
"$out/ask" demo
"$out/ask" sum   1 2 1 3
"$out/ask" pairs 1 2 1 3
"$out/ask" send 76657 1 3 2 1
"$out/ask" trace 76657 01
```

The first two questions take two columns in the order Q1 Q2 R1 R2. The sender takes a decimal program number and two **intact** rows in the order Q1 R1 Q2 R2. The receiver gets the sorted columns and the optional bit. The host accepts unsigned 64-bit row entries and widens the sum to 128 bits. The trace lists the instruction digit and A, B, C after each write.

```text
3
collision [[(1, 1), (2, 3)], [(1, 3), (2, 1)]]
piles [1, 2] [1, 3] bit 1 rows [(1, 3), (2, 1)]
[[13, 0, 1, 1], [2, 1, 1, 1], [10, 1, 0, 1], [13, 1, 0, 1]]
```

The host checks every input of a fixed program before trusting it on an untied pair. A tie skips the machine and the message. The teaching page deliberately lets a bad program through to show how the error travels. The command line rejects it. Try `send 76656 1 1 2 3`. That particular pair would work, but the program fails on input `01`.

## VM 0

The host compares the original rows **before sorting**. A is one if the first quotient exceeds the second, and B asks the same question of the remainders. C starts at zero. For untied rows the host needs to know whether exactly one column descends. That is XOR.

Each instruction reads two old cells and replaces a destination with their NAND. The result is zero only when both sources are one. A source can be repeated, and the destination can be one of the sources. The list is fixed, with no branching or reloading. Read C at the end.

| Write | Instruction | A B C for the crossed example |
| ---: | --- | --- |
| 0 | Host loads the comparison bits | 0 1 0 |
| 1 | C ← NAND A B | 0 1 1 |
| 2 | A ← NAND A C | 1 1 1 |
| 3 | B ← NAND B C | 1 0 1 |
| 4 | C ← NAND A B | 1 0 1 |

[Minimum.lean](lean/Minimum.lean) proves that two data cells cannot do this for any fixed sequence and that three writes cannot suffice. This program attains both bounds. The host, instruction storage, trace observer and control flow are outside the count.

Number A, B, C from zero. Number AA, AB, AC, BB, BC, CC from zero. Each digit is six times the destination number plus the source-pair number. The four digits 13, 2, 10, 13 in base 18 give decimal **76657**. The 18⁴ = 104,976 canonical sequences need **17 bits** to identify losslessly at fixed width. [Packing.lean](lean/Packing.lean) proves the width. Only [four programs](lean/Winners.lean) solve this exact pairing task.

## Run the checks

From this directory, use Python 3.11 or newer. The Python code uses the standard library. The first command needs no other tools. With the indicated tools already installed, the checks work offline and use temporary build directories.

```sh
python3 -B checks/page.py
python3 -B replay.py --rust-only
python3 -B replay.py --lean-only
python3 -B replay.py --films --kernels
```

- **Page.** Rebuild the reader in memory and check all 96 post-write states against a separate Boolean calculation. Optional interaction checks for both labs use `node checks/browser.cjs` with Playwright and Chrome. Set `CHROME_BIN` to use a local Chromium executable.
- **Rust.** Recreate the saved traces. Try every 17-bit encoding, all legal programs on all inputs, the three host questions, the history census, both switching examples and the refusal and consent controls. Study 07 was tested with rustc 1.100.1.
- **Lean.** Use [the pinned version](lean-toolchain), 4.37.0-rc1. The base replay checks 72 named results, including the recording proof in Study 07. Add `--films` for the eight longer full-history results. No Mathlib dependency.
- **Combined.** Plain `python3 -B replay.py` runs the base Lean and Rust checks. The last command above adds the history proofs and passes each of two exports through `leanchecker` and `lean4lean`. This option also needs `leanexport` and both readers on the path. See the [result inventory](checks/theorems.txt).

## What the result establishes

Lean proves statements about the specified machine. The Rust tests exercise a separate implementation. The division lab uses [recorded Rust traces](checks/traces.json). The Study 07 lab runs its own interpreter in the browser. Both proof readers see the same exported terms. None of these checks establishes how the real input bits were obtained, which binary ran elsewhere, or whether someone was free to make a choice.

A collision supplies two concrete histories that make a requested answer impossible from the specified observation alone. A timeout leaves the question open. [Follow the seven studies](STUDIES.md) to see how the answer changes when we change what an observer may inspect.

WISP PEACHES is named for Wisp. 🐾
