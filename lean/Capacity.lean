/- Finite injection bound for packing program addresses. -/
namespace WispCapacity

-- Swapping a chosen color with zero leaves a smaller palette above zero.
private def swap0 {k : Nat} (a i : Fin (k+1)) : Fin (k+1) :=
  if i = 0 then a else if i = a then 0 else i

private theorem twice {k : Nat} (a i : Fin (k+1)) : swap0 a (swap0 a i) = i := by
  unfold swap0
  split <;> split <;> grind

private theorem swap_inj {k : Nat} (a : Fin (k+1)) : Function.Injective (swap0 a) := by
  intro x y h
  simpa only [twice] using congrArg (swap0 a) h

-- Remove the first input and its image from an injection.
private def shrink {m k : Nat} (f : Fin (m+1) → Fin (k+1)) (h : Function.Injective f)
    (i : Fin m) : Fin k :=
  (swap0 (f 0) (f i.succ)).pred (by
    have ne : f i.succ ≠ f 0 := fun e => i.succ_ne_zero (h e)
    unfold swap0
    split
    · intro bad
      exact ne (by simp_all)
    · simp_all)

private theorem shrink_succ {m k : Nat} (f : Fin (m+1) → Fin (k+1))
    (h : Function.Injective f) (i : Fin m) :
    (shrink f h i).succ = swap0 (f 0) (f i.succ) := Fin.succ_pred _ _

private theorem shrink_inj {m k : Nat} (f : Fin (m+1) → Fin (k+1))
    (h : Function.Injective f) : Function.Injective (shrink f h) := by
  intro i j e
  have s := congrArg Fin.succ e
  rw [shrink_succ, shrink_succ] at s
  exact Fin.succ_inj.mp (h (swap_inj _ s))

theorem capacity {m k : Nat} (f : Fin m → Fin k) (h : Function.Injective f) :
    m ≤ k := by
  induction m generalizing k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases k with
    | zero => exact Fin.elim0 (f 0)
    | succ k => exact Nat.succ_le_succ (ih _ (shrink_inj f h))

end WispCapacity
