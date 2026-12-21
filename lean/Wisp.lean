import ReceiptRows

/- WISP · World-Inspected System of Proofs
   VM 0. A program is a fixed list of destructive NAND writes.
   Only the data cells are readable. Both sources see the old state. -/
namespace Wisp

structure Gate (ι : Type) where
  dst : ι
  lhs : ι
  rhs : ι

abbrev State (ι : Type) := ι → Bool
variable {ι : Type} [DecidableEq ι]

def step (g : Gate ι) (s : State ι) : State ι :=
  fun i => if i = g.dst then !(s g.lhs && s g.rhs) else s i

def run : List (Gate ι) → State ι → State ι
  | [], s => s
  | g :: gs, s => run gs (step g s)

inductive Cell where
  | a | b | c
  deriving DecidableEq

open Cell

def start (x y : Bool) : State Cell
  | a => x
  | b => y
  | c => false

def program : List (Gate Cell) :=
  [⟨c,a,b⟩, ⟨a,a,c⟩, ⟨b,b,c⟩, ⟨c,a,b⟩]

def bit (x y : Bool) := run program (start x y) c

theorem computes_xor : ∀ x y : Bool, bit x y = (x ^^ y) := by decide

-- Host contract. Inspect the original order before the two columns are sorted.
-- A tie is already visible in the piles. It needs no payload.
open ReceiptRows

def emit (w : Rows) : Option Bool :=
  if w.1.1 = w.2.1 ∨ w.1.2 = w.2.2 then none
  else some (bit (decide (w.2.1 < w.1.1)) (decide (w.2.2 < w.1.2)))

def recoverRows (piles : Columns) (msg : Option Bool) : Rows :=
  restore piles (msg.getD false)

theorem recovers (w : Rows) : recoverRows (visible w) (emit w) = intact w := by
  unfold emit recoverRows
  split
  · exact tie_needs_no_bit w (by assumption)
  · rename_i h
    have e : (decide (w.2.1 < w.1.1) ^^ decide (w.2.2 < w.1.2)) = crossed w := by
      unfold crossed intact
      split <;> by_cases p : w.2.1 < w.1.1 <;> by_cases q : w.2.2 < w.1.2 <;>
        simp [p, q] <;> omega
    rw [computes_xor, e]
    exact one_bit_suffices w

-- This is APCI's collision obstruction on the actual two worlds.
theorem piles_alone_fail :
    ¬ ∃ f : Columns → Rows, ∀ w : Rows, f (visible w) = intact w := by
  rintro ⟨f, ok⟩
  have h := congrArg f (two_worlds.1.trans two_worlds.2.1.symm)
  rw [ok, ok] at h
  exact two_worlds.2.2 h

-- The same loss is safe for another question.
theorem quotients_survive (w : Rows) :
    (visible w).quotients.1 + (visible w).quotients.2 = w.1.1 + w.2.1 := by
  simp only [visible, sorted]
  split <;> simp [Nat.add_comm]

example : emit straight17 = some false := rfl
example : emit crossed17 = some true := rfl
example : emit ((1,3),(1,1)) = none := rfl
example : emit ((2,1),(1,1)) = none := rfl
example : recoverRows wisp (some false) ≠ intact crossed17 := by decide

end Wisp

#print axioms Wisp.computes_xor
#print axioms Wisp.recovers
#print axioms Wisp.piles_alone_fail
#print axioms Wisp.quotients_survive
