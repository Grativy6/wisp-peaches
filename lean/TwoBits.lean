import Winners

/- Wispy PEACHES 02. One run, a known input, and a hidden winning word.
   The observer gets the normal output C. It is the same for all winners.
   A data probe reads one cell after write 1, 2 or 3. -/
namespace Wisp.History

abbrev Code := Bool × Bool
abbrev Probe := Fin 9

-- Row-major order A1 B1 C1 A2 B2 C2 A3 B3 C3. All four winners decode.
def tap (w : Nat) (x y : Bool) (p : Probe) : Bool :=
  let (a,b,c) := (snapshot w (p.val / 3 + 1) x y).getD (false,false,false)
  match p.val % 3 with
  | 0 => a
  | 1 => b
  | _ => c

-- The first answer selects which one of A3 and B3 we inspect.
-- Bit one asks if A changed. Bit two asks if the OTHER cell changed.
def adaptive (x y : Bool) (read : Probe → Bool) : Code :=
  let aFirst := read 3 ^^ x
  (aFirst, if aFirst then read 7 ^^ y else read 6 ^^ x)

def identify : Code → Nat
  | (true,  true)  => 76657
  | (true,  false) => 76766
  | (false, true)  => 79105
  | (false, false) => 79324

theorem two_suffice (w : Nat) (win : Solves w) :
    ∀ x y : Bool, (x && y) = false → identify (adaptive x y (tap w x y)) = w := by
  have h := (winners_iff w).mp win
  simp only [winners, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

-- Even an arbitrary one-bit summary cannot encode the four winners.
-- The known input and the common C result can be fixed in advance.
theorem one_impossible (report : Winner → Bool) : ¬ Function.Injective report := by
  intro inj
  let asFin : Bool → Fin 2 := fun b => if b then 1 else 0
  have sep : ∀ i j : Bool, asFin i = asFin j → i = j := by unfold asFin; decide
  have absurd := WispCapacity.capacity (fun i => asFin (report (pick i))) (by
    intro i j e
    exact exactly_four.1 (inj (sep _ _ e)))
  omega

theorem common_answer (w : Nat) (win : Solves w) (x y : Bool) :
    execute w x y = some (x ^^ y) := (solves_iff_xor w).mp win x y

def fixed (w : Nat) (x y : Bool) (p q : Probe) : Code :=
  (tap w x y p, tap w x y q)

-- Includes repeated probes, reversed order and simultaneous readings.
theorem fixed_collision : ∀ (x y : Bool) (p q : Probe),
    ∃ i j : Fin 4, i ≠ j ∧
      fixed (pick i).val x y p q = fixed (pick j).val x y p q := by
  decide +kernel

theorem no_fixed_decoder (x y : Bool) (p q : Probe) (decodePair : Code → Nat) :
    ¬ ∀ w : Nat, Solves w → decodePair (fixed w x y p q) = w := by
  intro ok
  obtain ⟨i,j,ne,same⟩ := fixed_collision x y p q
  have h := congrArg decodePair same
  rw [ok _ (pick i).property, ok _ (pick j).property] at h
  exact ne (exactly_four.1 (Subtype.ext h))

-- With three predetermined reads we can apply the same decision offline.
def three (x y a₂ a₃ b₃ : Bool) : Code :=
  let aFirst := a₂ ^^ x
  (aFirst, if aFirst then b₃ ^^ y else a₃ ^^ x)

theorem three_fixed_suffice (w : Nat) (win : Solves w) (x y : Bool)
    (h : (x && y) = false) :
    let r := tap w x y
    identify (three x y (r 3) (r 6) (r 7)) = w := two_suffice w win x y h

-- Input 11 hides the order of the middle operations completely.
theorem blind : ∀ t : Fin 5,
    snapshot 76657 t.val true true = snapshot 79105 t.val true true := by decide +kernel

-- If the host also exposes final A and B, those two cells have
-- already paid for two of the three reads. A2 alone is then enough.
def withFinalAB (w : Nat) (x y : Bool) : Nat :=
  let final := (snapshot w 4 x y).getD (false,false,false)
  identify (three x y (tap w x y 3) final.1 final.2.1)

theorem one_with_extra_output (w : Nat) (win : Solves w) :
    ∀ x y : Bool, (x && y) = false → withFinalAB w x y = w := by
  have h := (winners_iff w).mp win
  simp only [winners, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

-- A different interface can expose write destinations even when a
-- write leaves the old cell value in place. These are control signals.
def destinations (w : Nat) : Option Code :=
  match decode w with
  | some [_,g,h,_] => some (decide (g.dst = .a), decide (h.dst ≠ .c))
  | _ => none

theorem addresses_suffice (w : Nat) (win : Solves w) :
    (destinations w).map identify = some w := by
  have h := (winners_iff w).mp win
  simp only [winners, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

end Wisp.History

#print axioms Wisp.History.two_suffice
#print axioms Wisp.History.one_impossible
#print axioms Wisp.History.fixed_collision
#print axioms Wisp.History.three_fixed_suffice
#print axioms Wisp.History.blind
#print axioms Wisp.History.no_fixed_decoder
#print axioms Wisp.History.one_with_extra_output
#print axioms Wisp.History.addresses_suffice
