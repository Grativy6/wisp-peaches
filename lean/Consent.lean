import Refusal

/- Wispy PEACHES 06 · Who gets to say yes?
   One person, one specified action, one decision time. The host supplies
   the actual option to decline and the person's current reply. The
   requester supplies only the wording, recorded as lowercase tokens. -/
namespace Wisp.Consent

inductive Reply where
  | pending | no | yes | withdrawn
  deriving DecidableEq

structure Record where
  words : List String
  canDecline : Bool
  reply : Reply

def Please (r : Record) : Prop := "please" ∈ r.words

-- A deliberately narrow rule for affirmative consent on this record.
def Granted (r : Record) : Prop := r.canDecline = true ∧ r.reply = .yes

def plain : List String := ["may", "i", "pin", "your", "proof"]
def polite : List String := plain ++ ["please"]

theorem not_necessary : ¬ (∀ r, Granted r → Please r) := by
  intro necessary
  have h := necessary ⟨plain, true, .yes⟩ ⟨rfl, rfl⟩
  exact (by decide : "please" ∉ plain) h

theorem not_sufficient : ¬ (∀ r, Please r → Granted r) := by
  intro sufficient
  have h := sufficient ⟨polite, true, .no⟩ (by decide : "please" ∈ polite)
  cases h.2

-- Even a perfect copy of the request plus the option to decline cannot
-- tell us which answer the person gave. This works for *every* wording.
theorem missing_reply (words : List String) :
    ¬ ∃ read : List String → Bool → Bool, ∀ f a,
      (read words f = true ↔ Granted ⟨words, f, a⟩) := by
  rintro ⟨read, ok⟩
  have yes := (ok true .yes).mpr ⟨rfl, rfl⟩
  have no := (ok true .no).mp yes
  cases no.2

-- Even a recorded yes leaves the circumstances open.
theorem missing_choice (words : List String) :
    ¬ ∃ read : List String → Reply → Bool, ∀ f a,
      (read words a = true ↔ Granted ⟨words, f, a⟩) := by
  rintro ⟨read, ok⟩
  have free := (ok true .yes).mpr ⟨rfl, rfl⟩
  have forced := (ok false .yes).mp free
  cases forced.1

-- Reuse the swap's first three NAND writes. Invert the first result
-- still in C instead of combining the two intermediate results in A, B.
theorem last_write :
    decode 76661 = some (program.take 3 ++ [⟨.c, .c, .c⟩]) := rfl

theorem computes_and : ∀ x y, execute 76661 x y = some (x && y) := by decide

-- The light from 05 still reports XOR. On a free choice it gives the
-- opposite of the reply bit, even with the new program loaded.
theorem old_footer : ∀ yes : Bool,
    (Refusal.firstThree 76661 true yes).map Refusal.differs = some (!yes) := by decide

def check (r : Record) : Option Bool :=
  execute 76661 r.canDecline (decide (r.reply = .yes))

theorem check_iff (r : Record) : check r = some true ↔ Granted r := by
  simp [check, computes_and, Granted]

-- Editing the request alone cannot change the decision in this record.
theorem reword (r : Record) (words : List String) :
    check { r with words := words } = check r := rfl

-- What goes wrong if the host trusts the requester in place of the reply?
def mistaken (r : Record) : Option Bool :=
  execute 76661 r.canDecline (decide ("please" ∈ r.words))

theorem two_errors :
    (mistaken ⟨polite, true, .no⟩ = some true ∧ check ⟨polite, true, .no⟩ = some false) ∧
    (mistaken ⟨plain, true, .yes⟩ = some false ∧ check ⟨plain, true, .yes⟩ = some true) := by
  decide

end Wisp.Consent

#print axioms Wisp.Consent.not_necessary
#print axioms Wisp.Consent.not_sufficient
#print axioms Wisp.Consent.missing_reply
#print axioms Wisp.Consent.missing_choice
#print axioms Wisp.Consent.last_write
#print axioms Wisp.Consent.computes_and
#print axioms Wisp.Consent.old_footer
#print axioms Wisp.Consent.check_iff
#print axioms Wisp.Consent.reword
#print axioms Wisp.Consent.two_errors
