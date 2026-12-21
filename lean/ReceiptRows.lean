/- Receipt pairs, considered up to exchange of whole rows. Both sorted columns
   retain multiplicity. No chronological order is requested. -/

namespace ReceiptRows

abbrev Receipt := Nat × Nat
abbrev Rows := Receipt × Receipt

structure Columns where
  quotients : Nat × Nat
  remainders : Nat × Nat

def sorted (x y : Nat) : Nat × Nat :=
  if x ≤ y then (x, y) else (y, x)

-- Independent sorting erases the association. Sorting intact rows preserves it.
def visible (w : Rows) : Columns :=
  ⟨sorted w.1.1 w.2.1, sorted w.1.2 w.2.2⟩

def intact (w : Rows) : Rows :=
  if w.1.1 < w.2.1 ∨ (w.1.1 = w.2.1 ∧ w.1.2 ≤ w.2.2) then w else (w.2, w.1)

-- Tag true means that the smaller quotient went with the larger remainder.
def crossed (w : Rows) : Bool :=
  decide ((intact w).2.2 < (intact w).1.2)

def restore (c : Columns) (bit : Bool) : Rows :=
  let (a, b) := c.quotients
  let (x, y) := c.remainders
  if bit then ((a, y), (b, x)) else ((a, x), (b, y))

private theorem sorted_rev (x y : Nat) (h : y ≤ x) : sorted x y = (y, x) := by
  unfold sorted
  split
  · have : x = y := by omega
    subst x
    rfl
  · rfl

-- Upper bound for arbitrary pairs of receipts, including ties in either column.
theorem one_bit_suffices (w : Rows) :
    restore (visible w) (crossed w) = intact w := by
  rcases w with ⟨⟨a, x⟩, ⟨b, y⟩⟩
  by_cases h : a < b ∨ (a = b ∧ x ≤ y)
  · have ab : a ≤ b := by omega
    have eq : sorted a b = (a, b) := ite_eq_left ab
    by_cases xy : x ≤ y
    · have n : ¬ y < x := by omega
      have rev : sorted x y = (x, y) := ite_eq_left xy
      simp [restore, visible, crossed, intact, h, eq, rev, n]
    · have n : y < x := by omega
      have rev : sorted x y = (y, x) := ite_eq_right xy
      simp [restore, visible, crossed, intact, h, eq, rev, n]
  · have ba : b ≤ a := by omega
    have eq := sorted_rev a b ba
    by_cases yx : y ≤ x
    · have n : ¬ x < y := by omega
      have rev := sorted_rev x y yx
      simp [restore, visible, crossed, intact, h, eq, rev, n]
    · have n : x < y := by omega
      have xy : sorted x y = (x, y) := ite_eq_left (by omega : x ≤ y)
      simp [restore, visible, crossed, intact, h, eq, n, xy]

-- A tie in either column removes the need for a message on that input.
theorem tie_needs_no_bit (w : Rows) (tie : w.1.1 = w.2.1 ∨ w.1.2 = w.2.2) :
    restore (visible w) false = intact w := by
  have h : crossed w = false := by
    unfold crossed intact
    split <;> simp only [decide_eq_false_iff_not] <;> omega
  rw [← h, one_bit_suffices]

def slip (n d : Nat) : Receipt := (n / d, n % d)

def divide (n : Nat) (ds : Nat × Nat) : Rows :=
  (slip n ds.1, slip n ds.2)

def straight17 := divide 17 (16, 7)
def crossed17 := divide 17 (14, 8)
def wisp : Columns := ⟨(1, 2), (1, 3)⟩

theorem two_worlds :
    visible straight17 = wisp ∧ visible crossed17 = wisp ∧
    intact straight17 ≠ intact crossed17 :=
  ⟨rfl, rfl, by decide⟩

-- The sender sees the intact rows. The reader sees only the two columns and
-- the message. Already the fixed dividend 17 forces two distinct messages.
def Correct {M : Type} (send : Rows → M) (read : Columns → M → Rows) : Prop :=
  ∀ ds : Nat × Nat, read (visible (divide 17 ds)) (send (divide 17 ds)) =
    intact (divide 17 ds)

theorem messages_must_differ {M : Type} {send : Rows → M} {read : Columns → M → Rows}
    (ok : Correct send read) : send straight17 ≠ send crossed17 := by
  intro same
  have a : read (visible straight17) (send straight17) = intact straight17 := ok (16, 7)
  have b : read (visible crossed17) (send crossed17) = intact crossed17 := ok (14, 8)
  rw [two_worlds.1, same] at a
  rw [two_worlds.2.1] at b
  exact two_worlds.2.2 (a.symm.trans b)

theorem zero_bits_impossible :
    ¬ ∃ (send : Rows → Unit) (read : Columns → Unit → Rows), Correct send read := by
  rintro ⟨send, read, ok⟩
  exact messages_must_differ ok (Subsingleton.elim _ _)

theorem exactly_one_bit :
    (∃ (send : Rows → Bool) (read : Columns → Bool → Rows), Correct send read) ∧
    ¬ (∃ (send : Rows → Unit) (read : Columns → Unit → Rows), Correct send read) :=
  ⟨⟨crossed, restore, fun ds => one_bit_suffices (divide 17 ds)⟩, zero_bits_impossible⟩

-- Are these really all the suspects? Recover each divisor from a positive quotient.
def recover (n : Nat) (s : Receipt) : Nat := (n - s.2) / s.1

theorem recover_pos {n d : Nat} (pos : 0 < (slip n d).1) :
    recover n (slip n d) = d := by
  change 0 < n / d at pos
  have h : n - n % d = d * (n / d) := by
    have law := Nat.mod_add_div n d
    omega
  change (n - n % d) / (n / d) = d
  rw [h, Nat.mul_div_cancel _ pos]

private theorem pin {d : Nat} {s : Receipt} (h : slip 17 d = s) (pos : 0 < s.1) :
    d = recover 17 s := by
  rw [← h] at pos ⊢
  exact (recover_pos pos).symm

-- The four ordered answers below are exactly two unordered pairs.
theorem all_wisp_divisors (ds : Nat × Nat) :
    visible (divide 17 ds) = wisp ↔
      ds = (16, 7) ∨ ds = (7, 16) ∨ ds = (14, 8) ∨ ds = (8, 14) := by
  constructor
  · intro seen
    rcases ds with ⟨d, e⟩
    have h := one_bit_suffices (divide 17 (d, e))
    rw [seen] at h
    generalize crossed (divide 17 (d, e)) = tag at h
    unfold intact at h
    split at h
    · cases tag
      · change ((1, 1), (2, 3)) = (slip 17 d, slip 17 e) at h
        exact Or.inl (Prod.ext (pin (congrArg Prod.fst h.symm) (by decide))
          (pin (congrArg Prod.snd h.symm) (by decide)))
      · change ((1, 3), (2, 1)) = (slip 17 d, slip 17 e) at h
        exact Or.inr (Or.inr (Or.inl (Prod.ext (pin (congrArg Prod.fst h.symm) (by decide))
          (pin (congrArg Prod.snd h.symm) (by decide)))))
    · cases tag
      · change ((1, 1), (2, 3)) = (slip 17 e, slip 17 d) at h
        exact Or.inr (Or.inl (Prod.ext (pin (congrArg Prod.snd h.symm) (by decide))
          (pin (congrArg Prod.fst h.symm) (by decide))))
      · change ((1, 3), (2, 1)) = (slip 17 e, slip 17 d) at h
        exact Or.inr (Or.inr (Or.inr (Prod.ext (pin (congrArg Prod.snd h.symm) (by decide))
          (pin (congrArg Prod.fst h.symm) (by decide)))))
  · rintro (rfl | rfl | rfl | rfl) <;> rfl

example : restore wisp false = ((1, 1), (2, 3)) := rfl
example : restore wisp true = ((1, 3), (2, 1)) := rfl
example : crossed straight17 = false := rfl
example : crossed crossed17 = true := rfl

end ReceiptRows
