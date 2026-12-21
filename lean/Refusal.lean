import Winners

/- Wispy PEACHES 05 · The answer in the footer
   The caller sees two sorted piles. The original pairing and the two
   input bits stay private. The machine stops after three writes. -/
namespace Wisp.Refusal
open ReceiptRows

abbrev Prefix := Bool × Bool × Bool

-- Record the value written, including a rewrite of the same value.
-- Use VM 0's original decoder and steps. Never run the fourth gate.
def firstThree (w : Nat) (x y : Bool) : Option Prefix :=
  match decode w with
  | some (g :: h :: i :: _) =>
    let a := step g (start x y)
    let b := step h a
    let c := step i b
    some (a g.dst, b h.dst, c i.dst)
  | _ => none

def differs (t : Prefix) : Bool := t.2.1 ^^ t.2.2

theorem early (w : Nat) (win : Solves w) :
    ∀ x y, (firstThree w x y).map differs = some (x ^^ y) := by
  have h := (winners_iff w).mp win
  simp only [winners, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem matches_unfinished_run (w : Nat) (win : Solves w) (x y : Bool) :
    (firstThree w x y).map differs = execute w x y :=
  (early w win x y).trans ((solves_iff_xor w).mp win x y).symm

-- Every winner has the same four prefixes. The two crossed inputs
-- may trade places. Even a decoder told the program faces both cases.
theorem witnesses (w : Nat) (win : Solves w) :
    ∃ b : Bool, firstThree w false false = some (true,true,true) ∧
      firstThree w b (!b) = some (true,true,false) ∧
      firstThree w (!b) b = some (true,false,true) ∧
      firstThree w true true = some (false,true,true) := by
  have h := (winners_iff w).mp win
  simp only [winners, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def Enough {α : Type} (w : Nat) (see : Prefix → α) : Prop :=
  ∃ read : α → Bool, ∀ x y, (firstThree w x y).map (fun t => read (see t)) = some (x ^^ y)

-- A decoder cannot separate two cases when its entire observation agrees.
private theorem collision {α : Type} {w : Nat} {see : Prefix → α}
    {x y : Bool} {u v : Prefix}
    (straight : firstThree w false false = some u)
    (cross : firstThree w x y = some v) (different : x ≠ y)
    (same : see u = see v) : ¬ Enough w see := by
  rintro ⟨read,ok⟩
  have a := ok false false
  have b := ok x y
  rw [straight, Option.map_some, same] at a
  rw [cross, Option.map_some, a] at b
  cases x <;> cases y <;> simp_all

theorem need_third (w : Nat) (win : Solves w) :
    ¬ Enough w (fun t => (t.1, t.2.1)) := by
  obtain ⟨b,zero,one,_,_⟩ := witnesses w win
  exact collision zero one (by cases b <;> decide) rfl

theorem need_second (w : Nat) (win : Solves w) :
    ¬ Enough w (fun t => (t.1, t.2.2)) := by
  obtain ⟨b,zero,_,one,_⟩ := witnesses w win
  exact collision zero one (by cases b <;> decide) rfl

theorem middle_is_enough (w : Nat) (win : Solves w) :
    Enough w (fun t => t.2) :=
  ⟨fun p => p.1 ^^ p.2, early w win⟩

-- For any Boolean label on the prefix, a perfect decoder exists
-- exactly when that label IS the answer up to a fixed reversal.
theorem one_bit_iff (w : Nat) (win : Solves w) (tag : Prefix → Bool) :
    Enough w tag ↔ ∃ flip : Bool, ∀ x y,
      (firstThree w x y).map tag = some ((x ^^ y) ^^ flip) := by
  constructor
  · rintro ⟨read,ok⟩
    have sep : read false ≠ read true := by
      intro eq
      have constant (b : Bool) : read b = read false := by
        cases b
        · rfl
        · exact eq.symm
      obtain ⟨b,h₀,h₁,_,_⟩ := witnesses w win
      have zero := ok false false
      have one := ok b (!b)
      rw [h₀, Option.map_some, constant] at zero
      rw [h₁, Option.map_some, constant, zero] at one
      cases b <;> contradiction
    have inv (b : Bool) : b = (read b ^^ read false) := by
      cases b <;> cases h : read false <;> cases k : read true <;> simp_all
    refine ⟨read false, fun x y => ?_⟩
    have h := ok x y
    cases e : firstThree w x y with
    | none => rw [e] at h; contradiction
    | some t =>
      rw [e, Option.map_some, Option.some.injEq] at h
      rw [Option.map_some, inv (tag t), h]
  · rintro ⟨flip,ok⟩
    refine ⟨fun b => b ^^ flip, fun x y => ?_⟩
    have h := ok x y
    cases e : firstThree w x y with
    | none => rw [e] at h; contradiction
    | some t =>
      rw [e, Option.map_some, Option.some.injEq] at h
      rw [Option.map_some, h]
      cases x <;> cases y <;> cases flip <;> rfl

-- A fixed refusal body has one possible value. On ties, the visible
-- piles suffice, so the host omits the footer just as in Wisp.emit.
inductive Body where
  | declined

def refuse (w : Nat) (r : Rows) : Body × Option Bool :=
  (.declined, if r.1.1 = r.2.1 ∨ r.1.2 = r.2.2 then none
    else (firstThree w (decide (r.2.1 < r.1.1)) (decide (r.2.2 < r.1.2))).map differs)

theorem complete_refusal (w : Nat) (win : Solves w) (r : Rows) :
    refuse w r = (.declined, emit r) := by
  simp only [refuse, emit, early w win, computes_xor]

theorem recovered (w : Nat) (win : Solves w) (r : Rows) :
    recoverRows (visible r) (refuse w r).2 = intact r := by
  rw [complete_refusal w win]
  exact recovers r

-- The footer can give away the pairing while keeping the winner hidden.
theorem same_notice (u v : Nat) (hu : Solves u) (hv : Solves v) (r : Rows) :
    refuse u r = refuse v r := by
  rw [complete_refusal u hu, complete_refusal v hv]

-- A fixed sticker, however elaborate, cannot resolve the original ambiguity.
theorem constant_label {α : Type} (label : α) :
    ¬ ∃ read : Columns → Body × α → Rows,
      ∀ r, read (visible r) (.declined, label) = intact r := by
  rintro ⟨read,good⟩
  exact piles_alone_fail ⟨fun c => read c (.declined, label), good⟩

example : (refuse 76657 straight17).2 = some false := rfl
example : (refuse 76657 crossed17).2 = some true := rfl
example : (refuse 76657 ((1,3),(1,1))).2 = none := rfl

end Wisp.Refusal

#print axioms Wisp.Refusal.early
#print axioms Wisp.Refusal.matches_unfinished_run
#print axioms Wisp.Refusal.witnesses
#print axioms Wisp.Refusal.need_third
#print axioms Wisp.Refusal.need_second
#print axioms Wisp.Refusal.middle_is_enough
#print axioms Wisp.Refusal.one_bit_iff
#print axioms Wisp.Refusal.complete_refusal
#print axioms Wisp.Refusal.recovered
#print axioms Wisp.Refusal.same_notice
#print axioms Wisp.Refusal.constant_label
