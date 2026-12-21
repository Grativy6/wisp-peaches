import Wisp
import Capacity

/- Program storage is a separate question from data storage.
   Encode every sequence of four writes, keeping destination and order,
   identifying only the two source orders of each NAND. -/
namespace Wisp

open Cell

private def dest : Fin 3 → Cell
  | 0 => a
  | 1 => b
  | 2 => c

private def src : Fin 6 → Cell × Cell
  | 0 => (a,a)
  | 1 => (a,b)
  | 2 => (a,c)
  | 3 => (b,b)
  | 4 => (b,c)
  | 5 => (c,c)

def gate (i : Fin 18) : Gate Cell :=
  let s := src ⟨i.val % 6, by omega⟩
  ⟨dest ⟨i.val / 6, by omega⟩, s.1, s.2⟩

private def index : Cell → Nat | a => 0 | b => 1 | c => 2

private def srcId : Cell → Cell → Nat
  | a,a => 0
  | a,b | b,a => 1
  | a,c | c,a => 2
  | b,b => 3
  | b,c | c,b => 4
  | c,c => 5

def number (g : Gate Cell) : Fin 18 :=
  ⟨index g.dst * 6 + srcId g.lhs g.rhs, by
    rcases g with ⟨d,l,r⟩
    cases d <;> cases l <;> cases r <;> decide⟩

theorem distinct_digits : ∀ i : Fin 18, number (gate i) = i := by decide

theorem normalized_write (g : Gate Cell) (s : State Cell) :
    step (gate (number g)) s = step g s := by
  have flip (d l r : Cell) : step ⟨d,r,l⟩ s = step ⟨d,l,r⟩ s := by
    funext i
    simp only [step, Bool.and_comm]
  rcases g with ⟨d,l,r⟩
  cases d <;> cases l <;> cases r <;> first | rfl | exact flip _ _ _

abbrev Quad := Fin 18 × Fin 18 × Fin 18 × Fin 18
abbrev Address := Fin (18^4)

def rank (p : Quad) : Address :=
  ⟨((p.1.val * 18 + p.2.1.val) * 18 + p.2.2.1.val) * 18 + p.2.2.2.val, by omega⟩

def digits (z : Address) : Quad :=
  (⟨z.val / 5832, by omega⟩, ⟨z.val / 324 % 18, by omega⟩,
   ⟨z.val / 18 % 18, by omega⟩, ⟨z.val % 18, by omega⟩)

theorem round_trip (p : Quad) : digits (rank p) = p := by
  rcases p with ⟨i,j,k,l⟩
  simp only [digits, rank, Prod.mk.injEq, Fin.ext_iff]
  omega

theorem all_addresses (z : Address) : rank (digits z) = z := by
  apply Fin.ext
  simp only [rank, digits]
  omega

-- Width here is for a fixed-length lossless code for all canonical
-- four-write programs. Behavioral equivalence would be a different task.
theorem exact_width (bits : Nat) :
    (∃ f : Quad → Fin (2^bits), Function.Injective f) ↔ 17 ≤ bits := by
  constructor
  · rintro ⟨f,h⟩
    have enough := WispCapacity.capacity (fun z => f (digits z)) (by
      intro x y e
      simpa only [all_addresses] using congrArg rank (h e))
    by_cases lt : bits ≤ 16
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) lt
      omega
    · omega
  · intro h
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) h
    refine ⟨fun p => ⟨(rank p).val, by omega⟩, ?_⟩
    intro x y e
    have eq : rank x = rank y := Fin.ext (congrArg (fun z : Fin (2^bits) => z.val) e)
    simpa only [round_trip] using congrArg digits eq

def decode (word : Nat) : Option (List (Gate Cell)) :=
  if h : word < 18^4 then
    let (i,j,k,l) := digits ⟨word,h⟩
    some [gate i, gate j, gate k, gate l]
  else none

theorem first_word : decode 76657 = some program := rfl
example : decode 104976 = none := rfl
example : decode 131071 = none := rfl

def execute (word : Nat) (x y : Bool) : Option Bool :=
  (decode word).map fun p => run p (start x y) c

theorem packed_correct (x y : Bool) : execute 76657 x y = some (x ^^ y) := by
  unfold execute
  rw [first_word]
  exact congrArg some (computes_xor x y)

-- Flip the low bit. The code is still valid. The crossed example now fails.
example : execute 76656 false true = some false := rfl

end Wisp

#print axioms Wisp.normalized_write
#print axioms Wisp.exact_width
#print axioms Wisp.first_word
#print axioms Wisp.packed_correct
