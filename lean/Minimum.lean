import Wisp

/- Sizes count mutable data cells and executed NAND writes. No other
   data operations, external reloads, or data-dependent control flow.
   One fixed cell is read directly as the result. -/
namespace Wisp

def pair (x y : Bool) : State Bool := fun i => if i then y else x

-- A successful first write must keep opposite answers distinguishable.
-- With two cells only negating the destination in place does that.
private theorem first_write : ∀ d l r : Bool,
    (∀ x y u v : Bool,
      (∀ i : Bool, step ⟨d,l,r⟩ (pair x y) i = step ⟨d,l,r⟩ (pair u v) i) →
        (x ^^ y) = (u ^^ v)) → d = l ∧ d = r := by decide

theorem two_cells_fail (p : List (Gate Bool)) (out flip : Bool) :
    ¬ ∀ x y : Bool, run p (pair x y) out = ((x ^^ y) ^^ flip) := by
  induction p generalizing flip with
  | nil =>
    revert out flip
    decide
  | cons g gs ih =>
    intro ok
    rcases g with ⟨d,l,r⟩
    have keep := first_write d l r (by
      intro x y u v same
      have e := congrArg (fun s => run gs s out) (funext same)
      change run (⟨d,l,r⟩ :: gs) (pair x y) out =
        run (⟨d,l,r⟩ :: gs) (pair u v) out at e
      rw [ok, ok] at e
      cases flip <;> simpa using e)
    obtain ⟨rfl, rfl⟩ := keep
    apply ih (!flip)
    intro x y
    have h := ok (x ^^ !d) (y ^^ d)
    have undo : step ⟨d,d,d⟩ (pair (x ^^ !d) (y ^^ d)) = pair x y := by
      funext i
      cases d <;> cases i <;> cases x <;> cases y <;> rfl
    rw [run, undo] at h
    rw [h]
    cases d <;> cases x <;> cases y <;> cases flip <;> rfl

-- For the length bound we give the machine MORE power. It may keep
-- every earlier truth table forever and read any one as the answer.
-- The four entries are for 00, 01, 10 and 11, in that order.
private abbrev Table := Bool × Bool × Bool × Bool
private def goal : Table := (false,true,true,false)
private def seed : List Table :=
  [(false,false,true,true), (false,true,false,true), (false,false,false,false)]

private def combine (x y : Table) : Table :=
  (!(x.1 && y.1), !(x.2.1 && y.2.1), !(x.2.2.1 && y.2.2.1), !(x.2.2.2 && y.2.2.2))

private def misses : Nat → List Table → Bool
  | 0, ts => !(ts.contains goal)
  | n+1, ts => !(ts.contains goal) &&
      ts.all (fun x => ts.all (fun y => misses n (combine x y :: ts)))

set_option maxHeartbeats 1800000 in
private theorem short : misses 3 seed = true := by decide

variable {ι : Type} [DecidableEq ι]

private def table (s : Bool → Bool → State ι) (i : ι) : Table :=
  (s false false i, s false true i, s true false i, s true true i)

private theorem sound (p : List (Gate ι)) (out : ι) (n : Nat) (ts : List Table)
    (s : Bool → Bool → State ι) (bounded : p.length ≤ n) (miss : misses n ts = true)
    (included : ∀ i, table s i ∈ ts) :
    table (fun x y => run p (s x y)) out ≠ goal := by
  induction p generalizing n ts s with
  | nil =>
    have absent : goal ∉ ts := by
      cases n <;> simp [misses] at miss
      · exact miss
      · exact miss.1
    intro hit
    exact absent (hit ▸ included out)
  | cons g gs ih =>
    cases n with
    | zero => simp at bounded
    | succ n =>
      rw [misses, Bool.and_eq_true] at miss
      have next := List.all_eq_true.mp (List.all_eq_true.mp miss.2 _ (included g.lhs))
        _ (included g.rhs)
      apply ih n _ (fun x y => step g (s x y)) (by simpa using bounded) next
      intro i
      by_cases h : i = g.dst
      · exact List.mem_cons.mpr (Or.inl (by simp [table, step, h, combine]))
      · exact List.mem_cons.mpr (Or.inr (by simpa [table, step, h] using included i))

theorem four_writes_needed (p : List (Gate Cell)) (out : Cell)
    (ok : ∀ x y, run p (start x y) out = (x ^^ y)) : 4 ≤ p.length := by
  apply Nat.le_of_not_gt
  intro h
  have no := sound p out 3 seed start (by omega) short (by
    intro i
    cases i <;> decide)
  apply no
  simp [table, ok, goal]

theorem attained : program.length = 4 ∧
    ∀ x y, run program (start x y) Cell.c = (x ^^ y) := ⟨rfl, computes_xor⟩

end Wisp

#print axioms Wisp.two_cells_fail
#print axioms Wisp.four_writes_needed
#print axioms Wisp.attained
