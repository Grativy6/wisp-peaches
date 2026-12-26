# Did the same order still pass?

[WISP](../README.md) · [The six-quote exercise](https://github.com/Grativy6/lean-peaches/tree/16c6476bc9da068ba4a33b6ad6de3ee437c51947/examples/baskets/same-score) · [Machine test](../vm/review.rs) · [720 labeled pairs](pairs.tsv)

Christopher D. Pang with Hearthline · 26 December 2026. An application of VM 0 to Decision Basket 43.

Each version of a fictional review approves 348 of 720 orders. Feed the two answers for the **same order** to VM 0 as A and B. The question is whether this decision changed. The original word 76657 calculates exclusive or.

| Blue | Gold | Orders | 76657 | 76656 |
| --- | --- | ---: | --- | --- |
| 0 | 0 | 348 | 0 | 0 |
| 0 | 1 | 24 | 1 | 0 |
| 1 | 0 | 24 | 1 | 1 |
| 1 | 1 | 324 | 0 | 0 |

The original program finds 48 changes. Flipping its low bit misses **all 24 newly favorable decisions**. The 24 losses still register. Sort each column on its own and the original program sees no changes at all. The host erased the pairing before the program ran.

## Where the bits came from

The order is a permutation of 1 through 6. Position 1 is the quote matching everything. Positions 2 through 6 are rivals A through E. Test every position for removal once. Keep a quote when dropping it would leave an item without any matching quote. A bit is 1 if the broad quote survives alone.

| Item | Blue rivals | Gold rivals |
| --- | --- | --- |
| Plate | A B E | B C D |
| Cut | C D | A E |
| Finish | B C E | B C E |
| Delivery | D E | D E |

Try 451236. C and D go first. Only Blue has cleared every rival for cut. Now try 261345. A and E go first. Only Gold has cleared cut.

The TSV is a synthetic table shared with the CLEAN PEACHES decision exercise. The host checks all 720 different permutations and computes both inputs from the four item masks. It rejects a repeated key, invalid key, bad bit, missing row, wrong input and a swap preserving the totals. This last check uses the order labels. The VM only sees the two supplied bits.

## Replay

~~~sh
python3 -B replay.py --rust-only
~~~

Look for the line beginning **Decision basket 43**. The test compiles the same [VM source](../vm/wisp.rs) as the original labs. The [paired Lean and Rocq study](https://github.com/Grativy6/lean-peaches/tree/16c6476bc9da068ba4a33b6ad6de3ee437c51947/examples/baskets/same-score) proves the decision criterion and counts for the stated sheets. This finite host replay does not certify the compiler or establish that any buyer used this procedure.
