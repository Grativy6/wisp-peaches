import Census
import Evidence

/- The counts for the original VM 0 addresses. No instruction labels,
   program words or destination signals are included in a film. -/
namespace Wisp.Films

def tape (w : Address) : List D :=
  let (i,j,k,l) := digits w
  [i,j,k,l]

theorem original_code (w : Address) :
    decode w.val = some ((tape w).map gate) := by
  unfold decode
  rw [dite_eq_left w.isLt]
  rfl

private def address : List D → Address
  | [i,j,k,l] => rank (i,j,k,l)
  | _ => 0

private theorem address_tape (w : Address) : address (tape w) = w := all_addresses w

private theorem tape_address (p : List D) (h : p.length = 4) :
    tape (address p) = p := by
  match p with
  | i :: j :: k :: l :: rest =>
    have e : rest = [] := by simpa using h
    subst rest
    simp only [address, tape, round_trip]
  | [] | [_] | [_,_] | [_,_,_] => simp at h

def record (w : Address) := film opening (tape w)

-- Film equality is exactly equality at every tick on every input and cell.
theorem exact_observation (w v : Address) :
    record w = record v ↔ observe start (tape w) = observe start (tape v) :=
  same_film _ _

private theorem film_length (s : Frame) (p : List D) :
    (film s p).length = p.length := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih => simp only [film, List.length_cons, ih]

theorem four_frames (w : Address) : (record w).length = 4 := film_length _ _

-- The full set of suspects for any four-frame film, counted once each.
def suspects (ts : List Frame) := (explanations opening ts).map address

private theorem valid_tape (ts : List Frame) (h : ts.length = 4)
    (p : List D) (m : p ∈ explanations opening ts) : tape (address p) = p := by
  apply tape_address
  rw [← film_length opening, (explains _ _ _).mp m, h]

theorem suspects_nodup (ts : List Frame) (h : ts.length = 4) : (suspects ts).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (explanations_nodup opening ts)
  intro p q hp hq ne eq
  exact ne ((valid_tape ts h p hp).symm.trans
    ((congrArg tape eq).trans (valid_tape ts h q hq)))

theorem suspect_iff (ts : List Frame) (h : ts.length = 4) (w : Address) :
    w ∈ suspects ts ↔ record w = ts := by
  rw [suspects, List.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [record, valid_tape ts h p hp, ← explains]
    exact hp
  · intro e
    exact ⟨tape w, (explains _ _ _).mpr e, address_tape w⟩

private theorem size (ts : List Frame) : (suspects ts).length = weight opening ts :=
  List.length_map address

-- Exactly 17,682 reachable films. Their number is the maximum number
-- of distinct programs one could keep pairwise distinguishable.
theorem distinct_histories :
    ∃ xs : List (List Frame), xs.Nodup ∧ xs.length = 17682 ∧
      ∀ ts, ts ∈ xs ↔ ∃ w : Address, record w = ts := by
  refine ⟨inventory false 4 opening, inventory_nodup _ _ _,
    (inventory_length _ _ _).trans census.1, ?_⟩
  intro ts
  rw [inventory_iff, ← size]
  constructor
  · rintro ⟨h,pos,_⟩
    have : ∃ w, w ∈ suspects ts := by
      cases e : suspects ts with
      | nil => simp [e] at pos
      | cons w ws => exact ⟨w,.head _⟩
    obtain ⟨w,m⟩ := this
    exact ⟨w,(suspect_iff _ h w).mp m⟩
  · rintro ⟨w,rfl⟩
    have h := four_frames w
    have m := (suspect_iff _ h w).mpr rfl
    refine ⟨h, ?_, by simp⟩
    exact List.length_pos_iff.mpr (by intro e; simp [e] at m)

-- A singleton has exactly one actual program address.
theorem unique_histories :
    ∃ xs : List (List Frame), xs.Nodup ∧ xs.length = 6428 ∧
      ∀ ts, ts ∈ xs ↔ ts.length = 4 ∧ ∃ w, suspects ts = [w] := by
  refine ⟨inventory true 4 opening, inventory_nodup _ _ _,
    (inventory_length _ _ _).trans census.2.1, ?_⟩
  intro ts
  rw [inventory_iff, ← size, ← List.length_eq_one_iff]
  exact ⟨fun h => ⟨h.1, h.2.2 rfl⟩, fun h => ⟨h.1, by rw [h.2]; decide, fun _ => h.2⟩⟩

-- Transfer the singleton-film count to the original addresses.
def identified (w : Address) : Prop :=
  ∀ v : Address, record v = record w → v = w

private def sole (ts : List Frame) : Address := (suspects ts).headD 0

private theorem one_suspect (ts : List Frame) (h : ts.length = 4)
    (x : ∃ w, suspects ts = [w]) :
    record (sole ts) = ts ∧ identified (sole ts) := by
  obtain ⟨w, hw⟩ := x
  have e : sole ts = w := by simp [sole,hw]
  rw [e]
  have hit : record w = ts := (suspect_iff ts h w).mp (by simp [hw])
  refine ⟨hit, ?_⟩
  intro v eq
  have m := (suspect_iff ts h v).mpr (eq.trans hit)
  simpa [hw] using m

theorem unique_programs :
    ∃ ws : List Address, ws.Nodup ∧ ws.length = 6428 ∧
      ∀ w, w ∈ ws ↔ identified w := by
  obtain ⟨xs,nd,len,spec⟩ := unique_histories
  have known : ∀ ts ∈ xs, record (sole ts) = ts ∧ identified (sole ts) := by
    intro ts m
    exact one_suspect ts ((spec ts).mp m).1 ((spec ts).mp m).2
  refine ⟨xs.map sole, ?_, (List.length_map sole).trans len, ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne eq
    exact ne ((known _ ha).1.symm.trans ((congrArg record eq).trans (known _ hb).1))
  · intro w
    rw [List.mem_map]
    constructor
    · rintro ⟨ts,h,rfl⟩
      exact (known _ h).2
    · intro idw
      have h := four_frames w
      have m : w ∈ suspects (record w) := (suspect_iff _ h w).mpr rfl
      have only : suspects (record w) = [w] := by
        have ok := suspects_nodup _ h
        have all : ∀ v ∈ suspects (record w), v = w :=
          fun v vmem => idw v ((suspect_iff _ h v).mp vmem)
        cases e : suspects (record w) with
        | nil => simp [e] at m
        | cons u rest =>
          rw [e, List.nodup_cons] at ok
          rw [e] at all
          have eq := all u (.head _)
          subst u
          cases rest with
          | nil => rfl
          | cons v vs =>
            have same := all v (.tail _ (.head _))
            exact False.elim (ok.1 (List.mem_cons.mpr (.inl same.symm)))
      exact ⟨record w,(spec _).mpr ⟨h,w,only⟩,by simp [sole,only]⟩

def crowded : List Frame := [(15,10,0), (15,15,0), (15,15,0), (15,15,0)]

theorem largest_class :
    (∀ ts : List Frame, ts.length = 4 → (suspects ts).length ≤ 729) ∧
    crowded.length = 4 ∧ (suspects crowded).length = 729 := by
  constructor
  · intro ts h
    rw [size]
    have b := weight_le opening ts
    rw [h, census.2.2] at b
    exact b
  · refine ⟨rfl, ?_⟩
    rw [size]
    simp only [crowded, weight_step]
    decide +kernel

end Wisp.Films

#print axioms Wisp.Films.exact_observation
#print axioms Wisp.Films.suspects_nodup
#print axioms Wisp.Films.suspect_iff
#print axioms Wisp.Films.distinct_histories
#print axioms Wisp.Films.unique_histories
#print axioms Wisp.Films.unique_programs
#print axioms Wisp.Films.largest_class
