import Curtain

/- WISP 07 · A perfect recording
   One fixed word per run. The host may select a different word on the
   next input. Keep every post-write cell and every destination, including
   silent writes. The source addresses are a separate observation. -/
namespace Wisp.Switch
open Curtain Cell

abbrev Source := Question → Nat
abbrev Cells := Bool × Bool × Bool
abbrev Record := Option (List Cell) × List (Option Cells) × Reply

def fixed (w : Nat) : Source := fun _ => w
def choose (left : Bool) := if left then 76656 else 76659

-- The selector sees the original first input, before the VM modifies A.
def switch : Source := fun q => choose q.1

def record (source : Source) (q : Question) : Record :=
  let w := source q
  ((decode w).map (List.map Gate.dst),
   [1,2,3,4].map (fun t => snapshot w t q.1 q.2),
   actual w q)

theorem reference_wins : Solves 76657 :=
  (solves_iff_xor _).mpr packed_correct

theorem failures :
    (∀ x y, execute 76656 x y = some (x ^^ y) ↔ (x,y) ≠ (false,true)) ∧
    (∀ x y, execute 76659 x y = some (x ^^ y) ↔ (x,y) ≠ (true,false)) := by
  decide +kernel

theorem no_winner_runs (q : Question) : ¬ Solves (switch q) := by
  intro ok
  have h := (solves_iff_xor _).mp ok
  rcases q with ⟨x,y⟩
  cases x
  · exact (failures.2 true false).mp (h true false) rfl
  · exact (failures.1 false true).mp (h false true) rfl

theorem destinations (q : Question) :
    (record switch q).1 = some [c,a,b,c] := by
  rcases q with ⟨x,y⟩
  cases x <;> cases y <;> decide +kernel

-- Classify all ways of routing the four questions to this particular pair.
-- Mixed inputs force opposite choices. Either word works on the other two.
theorem route_iff (select : Question → Bool) :
    record (fun q => choose (select q)) = record (fixed 76657) ↔
    select (false,true) = false ∧ select (true,false) = true := by
  constructor
  · intro h
    have h₁ := congrArg (fun r : Record => r.2.2) (congrFun h (false,true))
    have h₂ := congrArg (fun r : Record => r.2.2) (congrFun h (true,false))
    change execute (choose (select (false,true))) false true = some true at h₁
    change execute (choose (select (true,false))) true false = some true at h₂
    constructor
    · cases e : select (false,true) <;> rw [e] at h₁ <;> contradiction
    · cases e : select (true,false) <;> rw [e] at h₂ <;> contradiction
  · rintro ⟨h₁,h₂⟩
    funext ⟨x,y⟩
    change record (fixed (choose (select (x,y)))) (x,y) = _
    cases x <;> cases y
    · cases select (false,false) <;> rfl
    · rw [h₁]; rfl
    · rw [h₂]; rfl
    · cases select (true,true) <;> rfl

theorem same_recording : record switch = record (fixed 76657) :=
  (route_iff Prod.fst).mpr ⟨rfl,rfl⟩

-- Among selectors seeing A alone, even the two remaining choices are forced.
theorem first_bit_iff (f : Bool → Bool) :
    record (fun q => choose (f q.1)) = record (fixed 76657) ↔ f = id := by
  rw [route_iff (fun q => f q.1)]
  constructor
  · rintro ⟨h₀,h₁⟩
    funext x
    cases x
    · exact h₀
    · exact h₁
  · rintro rfl
    exact ⟨rfl,rfl⟩

-- A single losing word can never do it. This supplies the lower bound.
theorem fixed_match_wins (w : Nat)
    (h : record (fixed w) = record (fixed 76657)) : Solves w := by
  apply (solves_iff_xor _).mpr
  intro x y
  have e := congrArg (fun r : Record => r.2.2) (congrFun h (x,y))
  exact e.trans (packed_correct x y)

-- Even a judge of the entire function (all labeled recordings at once)
-- cannot require a winning participant and accept every fixed winner.
theorem no_provenance :
    ¬ ∃ judge : (Question → Record) → Bool,
      (∀ w, Solves w → judge (record (fixed w)) = true) ∧
      (∀ s : Source, judge (record s) = true → ∃ q, Solves (s q)) := by
  rintro ⟨judge, accept, sound⟩
  obtain ⟨q,win⟩ := sound switch (by rw [same_recording]; exact accept 76657 reference_wins)
  exact no_winner_runs q win

-- A different instrument logs one bit from the actual final gate.
def repeated (w : Nat) : Option Bool := do
  let p ← decode w
  let g ← p.getLast?
  return decide (g.lhs = g.rhs)

theorem final_read (q : Question) : repeated (switch q) = some true := by
  rcases q with ⟨x,y⟩
  cases x <;> cases y <;> decide +kernel

theorem winners_read_two (w : Nat) (win : Solves w) : repeated w = some false := by
  have h := (winners_iff w).mp win
  simp only [winners, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

-- Different sources alone give no general certificate.
theorem distinct_insufficient :
    repeated 76658 = some false ∧ ¬ Solves 76658 := by
  rw [winners_iff]
  decide +kernel

end Wisp.Switch

#print axioms Wisp.Switch.reference_wins
#print axioms Wisp.Switch.failures
#print axioms Wisp.Switch.no_winner_runs
#print axioms Wisp.Switch.destinations
#print axioms Wisp.Switch.route_iff
#print axioms Wisp.Switch.same_recording
#print axioms Wisp.Switch.first_bit_iff
#print axioms Wisp.Switch.fixed_match_wins
#print axioms Wisp.Switch.no_provenance
#print axioms Wisp.Switch.final_read
#print axioms Wisp.Switch.winners_read_two
#print axioms Wisp.Switch.distinct_insufficient
