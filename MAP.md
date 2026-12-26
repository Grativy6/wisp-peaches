# Map of WISP PEACHES

[Start](README.md) · [Try two divisions](examples/index.html) · [Seven questions](STUDIES.md)

21 December 2026. Hearthline prepared this public foundation at Chris Pang’s request, from the WISP workshop and the two proof dependencies below. The public edition adds a Rust host, an offline reader and a per-observation uniqueness theorem. The starting [license](LICENSE) remains in place.

| Follow a question | Definition or proof | Executable check |
| --- | --- | --- |
| Did these two policies approve the same orders? | [Decision basket 43](checks/PAIRED-ORDERS.md) · 26 December 2026. Hearthline for Chris Pang’s paired-study update. This application uses the existing VM. | [720 inputs](checks/pairs.tsv) · [Comparison and controls](vm/review.rs) |
| Which rows could have produced these piles? | [Receipts](lean/ReceiptRows.lean) · [Exact tie condition](lean/Questions.lean) | [Three host questions](vm/ask.rs) |
| What fits in three cells? | [VM](lean/Wisp.lean) · [Minimum](lean/Minimum.lean) · [Finite injection bound](lean/Capacity.lean) · [Address width](lean/Packing.lean) | [Packed NAND machine](vm/wisp.rs) |
| Which word ran? | [01 · Winners](lean/Winners.lean) · [02 · Adaptive readings](lean/TwoBits.lean) | [Interpreter tests](vm/wisp.rs) · [Cell observations](vm/history.rs) |
| What if we record every cell? | [03 · Frames](lean/Films.lean) · [Count](lean/Census.lean) · [Meaning of the count](lean/Evidence.lean) · [Full history](lean/FullHistory.lean) | [Rust census](vm/history.rs) |
| What does a pass tell us? | [04 · Fixed service](lean/Curtain.lean) | [One-word check](vm/curtain.rs) |
| What survives a stop or a change of input? | [05 · Refusal](lean/Refusal.lean) · [06 · Consent](lean/Consent.lean) | [Two independent controls](vm/history.rs) |
| Can two losing words reproduce a winner’s recording? | [07 · The switch](lean/Switch.lean) | [Rust check](vm/history.rs) · [Watch the last write](examples/recording.html) |

## Reproduce the edition

- [Replay](replay.py) builds in a temporary directory. [Result names](checks/theorems.txt) list the 72 base and eight full-history checks. [Run instructions](README.md#run-the-checks) explain each option. Both extra readers use the same export for each group.
- [Traces](checks/traces.json) store six program addresses, four inputs each and four post-write states per input. [Page check](checks/page.py) compares every digit and cell with a separate calculation. The Rust replay also checks the actual interpreter against every trace.
- [Template](examples/panel.html.in) plus traces reproduce the [standalone page](examples/index.html). Use `python3 -B checks/page.py --render` to write HTML to standard output. [Browser checks](checks/browser.cjs) exercise both labs offline. The Study 07 page decodes each word and executes its four writes in the browser.

## Unresolved

VM 0 covers fixed straight-line NAND programs. The host supplies the original comparisons and circumstances. A verified compiler, proof that the compiled binary implements these semantics, and the source of a real observation remain separate questions.
