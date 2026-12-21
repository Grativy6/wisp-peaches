import Winners

/- Wispy PEACHES 04 · The curtain
   The verifier sees only the answer service. It never needs a word, gate,
   address, register dump, timing sample or write history. The service is
   assumed to run one fixed deterministic VM 0 word for the whole check. -/
namespace Wisp.Curtain

abbrev Question := Bool × Bool
abbrev Reply := Option Bool
abbrev Service := Question → Reply
abbrev Transcript := Reply × Reply × Reply × Reply

def actual (w : Nat) : Service := fun (x,y) => execute w x y
def model : Service := fun (x,y) => some (x ^^ y)

def inspect (f : Service) : Transcript :=
  (f (false,false), f (false,true), f (true,false), f (true,true))

def check (f : Service) : Bool :=
  decide (inspect f = (some false, some true, some true, some false))

theorem full_test (f : Service) : check f = true ↔ f = model := by
  rw [check, decide_eq_true_eq]
  constructor
  · intro h
    simp only [inspect, Prod.mk.injEq] at h
    funext ⟨x,y⟩
    cases x <;> cases y
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · rintro rfl
    rfl

-- This connects all four public calls to all natural-number receipt pairs.
theorem check_iff_solves (w : Nat) : check (actual w) = true ↔ Solves w := by
  rw [full_test, solves_iff_xor]
  constructor
  · intro e x y
    exact congrFun e (x,y)
  · intro h
    funext ⟨x,y⟩
    exact h x y

-- Keep the witness on the local side. Return a reader with its full
-- correctness proof, or nothing. The word is fixed before any question.
open ReceiptRows
abbrev Reader := {f : Rows → Option Rows // ∀ r, f r = some (intact r)}

def certify (w : Nat) : Option Reader :=
  if h : check (actual w) = true then
    some ⟨readRows w, (check_iff_solves w).mp h⟩
  else none

theorem certify_iff (w : Nat) (reader : Reader) :
    certify w = some reader ↔ Solves w ∧ reader.val = readRows w := by
  unfold certify
  split
  · rename_i h
    rw [Option.some.injEq, and_iff_right ((check_iff_solves w).mp h)]
    exact ⟨fun e => congrArg Subtype.val e.symm, fun e => Subtype.ext e.symm⟩
  · rename_i h
    simp [← check_iff_solves, h]

-- The accepted reader itself can be simulated without a program number.
def ideal : Reader := ⟨fun r => some (intact r), fun _ => rfl⟩

theorem public_reader (w : Nat) :
    certify w = some ideal ↔ Solves w := by
  rw [certify_iff]
  exact ⟨And.left, fun h => ⟨h, funext fun r => (h r).symm⟩⟩

-- Every observation through this interface on a passing word can be
-- reproduced using the public specification alone. Even the choice of
-- future questions may depend on earlier answers.
theorem simulate {α : Type} (observe : Service → α) (w : Nat) (win : Solves w) :
    observe (actual w) = observe model :=
  congrArg observe ((full_test _).mp ((check_iff_solves w).mpr win))

theorem four_possible (w : Nat) :
    inspect (actual w) = inspect model ↔ w ∈ winners := by
  rw [← winners_iff, ← check_iff_solves, check, decide_eq_true_eq]
  rfl

-- On the promise of success, exactly the facts shared by the four
-- winners can be inferred through this interface.
theorem readable_iff {α : Type} (fact : Nat → α) :
    (∃ read : Service → α, ∀ w, Solves w → read (actual w) = fact w) ↔
    (∀ u v, Solves u → Solves v → fact u = fact v) := by
  constructor
  · rintro ⟨read, good⟩ u v hu hv
    rw [← good u hu, ← good v hv, simulate read u hu, simulate read v hv]
  · intro shared
    exact ⟨fun _ => fact (pick 0).val, fun w hw =>
      shared _ _ (pick 0).property hw⟩

theorem no_identification :
    ¬ ∃ guess : Service → Nat, ∀ w, Solves w → guess (actual w) = w := by
  intro h
  have eq := (readable_iff id).mp h 76657 79105
    ((winners_iff _).mpr (by decide)) ((winners_iff _).mpr (by decide))
  contradiction

-- An observer who knows the public search space can deduce this much
-- from success alone. Digit 13 means C gets NAND(A,B).
theorem first_write_forced (w : Nat) (win : Solves w) :
    (decode w).map (fun p => (p.map number).head?) = some (some 13) := by
  have h := (winners_iff w).mp win
  simp only [winners, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

-- If a trusted checker releases only its verdict, even two failures
-- have the same public result. Direct calls can distinguish failures.
theorem verdict_only (u v : Nat) :
    check (actual u) = check (actual v) ↔ (Solves u ↔ Solves v) := by
  rw [← check_iff_solves, ← check_iff_solves]
  cases check (actual u) <;> cases check (actual v) <;> decide

example : check (actual 76656) = check (actual 444) ∧
    inspect (actual 76656) ≠ inspect (actual 444) := by decide +kernel

-- A legal counterexample for each possible unasked question.
def near : Question → Nat
  | (false,false) => 229
  | (false,true)  => 76656
  | (true,false)  => 444
  | (true,true)   => 2497

theorem one_miss (q : Question) :
    near q < 18^4 ∧ actual (near q) q ≠ model q ∧
    ∀ r, r ≠ q → actual (near q) r = model r := by
  rcases q with ⟨x,y⟩
  cases x <;> cases y <;>
    refine ⟨by decide, by decide, fun ⟨a,b⟩ => ?_⟩ <;>
    cases a <;> cases b <;> decide +kernel

-- Arbitrary terminating decision trees with one reply per query.
inductive Test where
  | endTest (verdict : Bool)
  | ask (q : Question) (next : Reply → Test)

def runTest : Test → Service → Bool
  | .endTest b, _ => b
  | .ask q next, f => runTest (next (f q)) f

def asked : Test → Service → List Question
  | .endTest _, _ => []
  | .ask q next, f => q :: asked (next (f q)) f

private theorem same_path (t : Test) (f g : Service)
    (agree : ∀ q ∈ asked t f, g q = f q) : runTest t g = runTest t f := by
  induction t with
  | endTest => rfl
  | ask q next ih =>
    rw [asked] at agree
    rw [runTest, runTest, agree q (.head _)]
    exact ih _ (fun r h => agree r (.tail _ h))

-- All four distinct questions are necessary on every accepting path,
-- even if the test only promises correctness on valid words.
theorem every_question (t : Test)
    (correct : ∀ w, w < 18^4 → (runTest t (actual w) = true ↔ Solves w))
    (w : Nat) (win : Solves w) (q : Question) : q ∈ asked t (actual w) := by
  have bound : w < 18^4 := by
    have h := (winners_iff w).mp win
    simp only [winners, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have ident := (full_test _).mp ((check_iff_solves w).mpr win)
  by_cases mem : q ∈ asked t (actual w)
  · exact mem
  · obtain ⟨valid,bad,other⟩ := one_miss q
    have equal := same_path t (actual w) (actual (near q)) (by
      intro r hr
      rw [ident]
      exact other r (fun e => mem (e ▸ hr)))
    have falseWin := (correct _ valid).mp (equal.trans ((correct _ bound).mpr win))
    exact False.elim (bad (congrFun ((full_test _).mp ((check_iff_solves _).mpr falseWin)) q))

-- Drop the fixed-word condition. Two different losers can take turns.
def changing (q : Question) := if q = (false,true) then 444 else 76656

theorem two_losers :
    ¬ Solves 444 ∧ ¬ Solves 76656 ∧
    check (fun q => actual (changing q) q) = true := by
  rw [winners_iff, winners_iff]
  decide +kernel

-- No judge of answers alone can both accept every honest winner and
-- guarantee that even ONE of the words used in a switching run wins.
theorem no_provenance :
    ¬ ∃ judge : Service → Bool,
      (∀ w, Solves w → judge (actual w) = true) ∧
      (∀ source : Question → Nat, judge (fun q => actual (source q) q) = true →
        ∃ q, Solves (source q)) := by
  rintro ⟨judge, accepts, requiresWinner⟩
  obtain ⟨bad₁, bad₂, passes⟩ := two_losers
  have h := accepts (pick 0).val (pick 0).property
  rw [simulate judge _ (pick 0).property] at h
  obtain ⟨q, wins⟩ := requiresWinner changing (by rw [(full_test _).mp passes, h])
  unfold changing at wins
  split at wins
  · exact bad₁ wins
  · exact bad₂ wins

-- Replay the certified reader on both pairs of receipts for 17 and a tie.
private def tryRead (w : Nat) (r : Rows) := (certify w).bind fun f => f.val r
#guard winners.all (fun w => [straight17, crossed17, ((1,3),(1,1))].all
  (fun r => tryRead w r == some (intact r)))
#guard [444, 76656, 104976].all (fun w => (certify w).isNone)

end Wisp.Curtain

#print axioms Wisp.Curtain.check_iff_solves
#print axioms Wisp.Curtain.certify_iff
#print axioms Wisp.Curtain.public_reader
#print axioms Wisp.Curtain.simulate
#print axioms Wisp.Curtain.four_possible
#print axioms Wisp.Curtain.readable_iff
#print axioms Wisp.Curtain.no_identification
#print axioms Wisp.Curtain.first_write_forced
#print axioms Wisp.Curtain.verdict_only
#print axioms Wisp.Curtain.every_question
#print axioms Wisp.Curtain.two_losers
#print axioms Wisp.Curtain.no_provenance
