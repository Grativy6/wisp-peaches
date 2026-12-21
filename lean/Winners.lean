import Packing

/- Wispy PEACHES 01. Count programs, keeping output cell C fixed.
   A pair of source registers is unordered, as in Packing.lean. -/
namespace Wisp
open Cell ReceiptRows

-- Four rows of a truth table at once. Low bit first, the inputs
-- are 00, 01, 10, 11. The four output bits we want are 0, 1, 1, 0.
private abbrev D := Fin 18
private abbrev Tables := Cell → Nat
private def initial : Tables
  | a => 12
  | b => 10
  | c => 0

private def write (s : Tables) (i : D) : Tables :=
  let g := gate i
  fun r => if r = g.dst then (s g.lhs &&& s g.rhs) ^^^ 15 else s r

-- If the last write leaves C alone, C must already be 6. Otherwise
-- the two sources must have AND = 9, whose four-bit complement is 6.
private def viable (x y z : Nat) : Bool :=
  z == 6 || x == 9 || y == 9 || z == 9 ||
  (x &&& y) == 9 || (x &&& z) == 9 || (y &&& z) == 9

private def afterThree (i j k : D) := write (write (write initial i) j) k

private def live (i j k : D) : Bool :=
  let s := afterThree i j k
  viable (s a) (s b) (s c)

private def prefixes : List (D × D × D) :=
  let ds := List.finRange 18
  ds.flatMap fun i => ds.flatMap fun j =>
    (ds.filter (live i j)).map fun k => (i,j,k)

-- Do all four ordinary VM runs produce the table we computed?
private def pack (p q r s : Bool) : Nat :=
  p.toNat + 2 * q.toNat + 4 * r.toNat + 8 * s.toNat

private def tables (f : Bool → Bool → State Cell) : Tables :=
  fun i => pack (f false false i) (f false true i) (f true false i) (f true true i)

private theorem nand_table : ∀ p q r s t u v w : Bool,
    pack (!(p && t)) (!(q && u)) (!(r && v)) (!(s && w)) =
    (pack p q r s &&& pack t u v w) ^^^ 15 := by decide +kernel

private theorem start_tables : tables start = initial := by
  funext i
  cases i <;> rfl

private theorem step_tables (f : Bool → Bool → State Cell) (i : D) :
    tables (fun x y => step (gate i) (f x y)) = write (tables f) i := by
  funext r
  by_cases e : r = (gate i).dst
  · simp only [tables, step, write, ite_eq_left e]
    exact nand_table _ _ _ _ _ _ _ _
  · simp only [tables, step, write, ite_eq_right e]

private theorem last_requires (s : Tables) (l : D) (hit : write s l c = 6) :
    viable (s a) (s b) (s c) = true := by
  simp only [viable, Bool.or_eq_true, beq_iff_eq]
  unfold write at hit
  split at hit
  · have h := congrArg (fun n : Nat => n ^^^ 15) hit
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h
    change s (gate l).lhs &&& s (gate l).rhs = 9 at h
    cases h₁ : (gate l).lhs <;> cases h₂ : (gate l).rhs <;>
      rw [h₁, h₂] at h <;> try rw [Nat.and_self] at h
    all_goals grind
  · simp [hit]

private def output (i j k l : D) (x y : Bool) : Bool :=
  run [gate i, gate j, gate k, gate l] (start x y) c

private theorem must_be_live (i j k l : D) (ok : ∀ x y, output i j k l x y = (x ^^ y)) :
    (i,j,k) ∈ prefixes := by
  have h : tables (fun x y => run [gate i,gate j,gate k,gate l] (start x y)) c = 6 := by
    change pack (output i j k l false false) (output i j k l false true)
      (output i j k l true false) (output i j k l true true) = 6
    rw [ok, ok, ok, ok]
    rfl
  simp only [run, step_tables, start_tables] at h
  have e : live i j k = true := last_requires _ l h
  unfold prefixes
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_flatMap.mpr
    ⟨j, List.mem_finRange _, List.mem_map.mpr
      ⟨k, List.mem_filter.mpr ⟨List.mem_finRange _, e⟩, rfl⟩⟩⟩

def winners : List Nat := [76657, 76766, 79105, 79324]

private def remaining : List (D × D × D) :=
  [(13,2,10), (13,2,16), (13,10,2), (13,10,14)]

-- Check all 18 final writes for each surviving three-write prefix.
private theorem finish : ∀ p ∈ remaining, ∀ l : D,
    (∀ x y, output p.1 p.2.1 p.2.2 l x y = (x ^^ y)) →
      (rank (p.1,p.2.1,p.2.2,l)).val ∈ winners := by
  simp only [remaining, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, fun p hp => by cases hp⟩ <;> decide +kernel

def ComputesXor (word : Nat) : Prop :=
  ∀ x y, execute word x y = some (x ^^ y)

-- Apply the actual VM output to the piles. Unknown instructions fail.
-- The tie case consumes no bit and needs no execution.
def readRows (word : Nat) (w : Rows) : Option Rows :=
  if w.1.1 = w.2.1 ∨ w.1.2 = w.2.2 then some (restore (visible w) false)
  else (execute word (decide (w.2.1 < w.1.1)) (decide (w.2.2 < w.1.2))).map
    (restore (visible w))

def Solves (word : Nat) : Prop := ∀ w, readRows word w = some (intact w)

-- The two actual pairs of divisions of 17 in both row orders force all four inputs.
private theorem force_bit (b : Option Bool) (t : Bool) :
    b.map (restore wisp) = some (restore wisp t) → b = some t := by
  cases b with
  | none => simp
  | some b => cases b <;> cases t <;> decide

theorem solves_iff_xor (word : Nat) : Solves word ↔ ComputesXor word := by
  constructor
  · intro ok x y
    apply force_bit
    cases x <;> cases y
    · exact ok straight17
    · exact ok crossed17
    · exact ok (crossed17.2, crossed17.1)
    · exact ok (straight17.2, straight17.1)
  · intro ok w
    unfold readRows
    split
    · exact congrArg some (tie_needs_no_bit w (by assumption))
    · rename_i h
      rw [ok, ← computes_xor]
      have e := recovers w
      unfold emit at e
      rw [ite_eq_right h] at e
      exact congrArg some e

private theorem no_others (complete : prefixes = remaining) (word : Nat)
    (ok : ComputesXor word) : word ∈ winners := by
  by_cases h : word < 18^4
  · let z : Address := ⟨word,h⟩
    obtain ⟨i,j,k,l,eq⟩ : ∃ i j k l, digits z = (i,j,k,l) :=
      ⟨_,_,_,_, rfl⟩
    have good : ∀ x y, output i j k l x y = (x ^^ y) := by
      intro x y
      have e := ok x y
      unfold execute decode at e
      rw [dite_eq_left h] at e
      change Option.map _ (some [gate (digits z).1, gate (digits z).2.1,
        gate (digits z).2.2.1, gate (digits z).2.2.2]) = _ at e
      rw [eq] at e
      exact Option.some.inj e
    have mem := must_be_live i j k l good
    rw [complete] at mem
    have address : (rank (i,j,k,l)).val = word := by rw [← eq, all_addresses]
    rw [← address]
    exact finish (i,j,k) mem l good
  · have e := ok false false
    simp [execute, decode, h] at e

private theorem all_work (word : Nat) (h : word ∈ winners) : ComputesXor word := by
  simp only [winners, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> unfold ComputesXor <;> decide +kernel

-- The kernel checks all 18³ prefixes. No native_decide or Rust oracle.
set_option maxHeartbeats 1000000 in
private theorem shortlist : prefixes = remaining := by decide +kernel

theorem winners_iff (word : Nat) : Solves word ↔ word ∈ winners :=
  (solves_iff_xor word).trans ⟨no_others shortlist word, all_work word⟩

-- A bijection with Fin 4 counts distinct addresses, including the first program.
abbrev Winner := {word : Nat // Solves word}

def pick (i : Fin 4) : Winner :=
  ⟨winners.get i, (winners_iff _).mpr (List.get_mem _ _)⟩

theorem exactly_four : Function.Injective pick ∧ Function.Surjective pick := by
  constructor
  · have nd : winners.Nodup := by decide
    intro i j eq
    have same : winners[i.val] = winners[j.val] := congrArg Subtype.val eq
    exact Fin.ext (nd.getElem_inj.mp same)
  · rintro ⟨w, hw⟩
    obtain ⟨i, eq⟩ := List.mem_iff_get.mp ((winners_iff w).mp hw)
    exact ⟨i, Subtype.ext eq⟩

-- Program identity and final-state identity differ. In the first and
-- third winners the two middle writes commute, even on the full state.
def snapshot (word count : Nat) (x y : Bool) : Option (Bool × Bool × Bool) :=
  (decode word).map fun p =>
    let s := run (p.take count) (start x y)
    (s a, s b, s c)

theorem same_finish : ∀ x y, snapshot 76657 4 x y = snapshot 79105 4 x y := by
  decide +kernel

theorem different_middle :
    snapshot 76657 2 false true = some (true,true,true) ∧
    snapshot 79105 2 false true = some (false,false,true) := by decide +kernel

end Wisp

#print axioms Wisp.solves_iff_xor
#print axioms Wisp.winners_iff
#print axioms Wisp.exactly_four
#print axioms Wisp.same_finish
#print axioms Wisp.different_middle
#eval Wisp.winners
