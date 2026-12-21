import Wisp
/- The host has the two sorted piles. Does this particular observation force
   a unique answer? We allow all pairs of natural-number rows. -/
namespace Wisp.Questions
open ReceiptRows

def Tied (c : Columns) : Prop :=
  c.quotients.1 = c.quotients.2 ∨ c.remainders.1 = c.remainders.2

def UniqueAt (c : Columns) : Prop :=
  ∀ u v, visible u = c → visible v = c → intact u = intact v

private theorem tied_sorted (a b : Nat) :
    (sorted a b).1 = (sorted a b).2 ↔ a = b := by
  unfold sorted
  split <;> simp [eq_comm]

theorem tied_restores (u : Rows) (t : Tied (visible u)) :
    restore (visible u) false = intact u := by
  apply tie_needs_no_bit
  simpa only [Tied, visible, tied_sorted] using t

-- Exhibit both surviving answers, even when no source rows were retained.
theorem two_joins (c : Columns)
    (hq : c.quotients.1 < c.quotients.2) (hr : c.remainders.1 < c.remainders.2) :
    visible (restore c false) = c ∧ visible (restore c true) = c ∧
    intact (restore c false) ≠ intact (restore c true) := by
  rcases c with ⟨⟨a, b⟩, ⟨x, y⟩⟩
  change a < b at hq
  change x < y at hr
  have ab : sorted a b = (a, b) := ite_eq_left (Nat.le_of_lt hq)
  have xy : sorted x y = (x, y) := ite_eq_left (Nat.le_of_lt hr)
  have yx : sorted y x = (x, y) := ite_eq_right (Nat.not_le.mpr hr)
  simp [restore, visible, intact, ab, xy, yx, hq, Nat.ne_of_lt hr]

theorem unique_iff (c : Columns)
    (hq : c.quotients.1 ≤ c.quotients.2) (hr : c.remainders.1 ≤ c.remainders.2) :
    UniqueAt c ↔ Tied c := by
  constructor
  · intro only
    by_cases q : c.quotients.1 = c.quotients.2
    · exact Or.inl q
    by_cases r : c.remainders.1 = c.remainders.2
    · exact Or.inr r
    obtain ⟨hu, hv, diff⟩ := two_joins c (Nat.lt_of_le_of_ne hq q) (Nat.lt_of_le_of_ne hr r)
    exact False.elim (diff (only _ _ hu hv))
  · intro tie u v hu hv
    rw [← tied_restores u (hu.symm ▸ tie), ← tied_restores v (hv.symm ▸ tie), hu, hv]

end Wisp.Questions
#print axioms Wisp.Questions.tied_restores
#print axioms Wisp.Questions.two_joins
#print axioms Wisp.Questions.unique_iff
