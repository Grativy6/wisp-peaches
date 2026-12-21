import Films
/- Why the two counts measure observations. All frames are packed without
   loss. The film list contains no duplicates. For each film we construct
   a duplicate-free list of every program that could have caused it. -/
namespace Wisp.Films

-- Bit positions 0..3 are the labeled inputs 00, 01, 10, 11.
abbrev View := Bool → Bool → State Cell

def pack (p q r s : Bool) : Nat :=
  p.toNat + 2 * q.toNat + 4 * r.toNat + 8 * s.toNat

def column (v : View) (i : Cell) : Nat :=
  pack (v false false i) (v false true i) (v true false i) (v true true i)

def frame (v : View) : Frame := (column v .a, column v .b, column v .c)

private theorem lossless : ∀ p q r s t u v w : Bool,
    pack p q r s = pack t u v w → p = t ∧ q = u ∧ r = v ∧ s = w := by decide +kernel

private theorem cell_value (v : View) (i : Cell) :
    readCell (frame v) i = column v i := by cases i <;> rfl

theorem frame_injective : Function.Injective frame := by
  intro f g h
  funext x y i
  have e := congrArg (fun t => readCell t i) h
  simp only [cell_value] at e
  have q := lossless _ _ _ _ _ _ _ _ e
  cases x <;> cases y
  · exact q.1
  · exact q.2.1
  · exact q.2.2.1
  · exact q.2.2.2

private theorem pack_nand : ∀ p q r s t u v w : Bool,
    pack (!(p && t)) (!(q && u)) (!(r && v)) (!(s && w)) =
    (pack p q r s &&& pack t u v w) ^^^ 15 := by decide +kernel

def tick (v : View) (i : D) : View := fun x y => step (gate i) (v x y)

theorem exact_step (v : View) (i : D) :
    frame (tick v i) = advance (frame v) i := by
  unfold advance
  simp only [cell_value]
  cases h : (gate i).dst <;>
    simp [frame, column, tick, step, h, -Bool.not_and, pack_nand]

def film : Frame → List D → List Frame
  | _, [] => []
  | s, i :: p => let t := advance s i; t :: film t p

def observe : View → List D → List View
  | _, [] => []
  | v, i :: p => let w := tick v i; w :: observe w p

theorem exact_film (p : List D) (v : View) :
    film (frame v) p = (observe v p).map frame := by
  induction p generalizing v with
  | nil => rfl
  | cons i p ih => simp only [film, observe, List.map_cons, ← exact_step, ih]

theorem same_film (p q : List D) :
    film opening p = film opening q ↔ observe start p = observe start q := by
  change film (frame start) p = film (frame start) q ↔ _
  rw [exact_film, exact_film]
  suffices h : ∀ u v : List View, u.map frame = v.map frame → u = v from
    ⟨h _ _, fun e => congrArg (List.map frame) e⟩
  intro u
  induction u with
  | nil => intro v; cases v <;> simp
  | cons a u ih =>
    intro v
    cases v with
    | nil => simp
    | cons b v =>
      simp only [List.map_cons, List.cons.injEq]
      exact fun h => ⟨frame_injective h.1, ih _ h.2⟩

-- The grouped list has one entry per distinct frame, with its exact count.
abbrev Bins := List (Frame × Nat)
abbrev keys (bs : Bins) := bs.map Prod.fst

private theorem keys_bump (f t : Frame) (bs : Bins) :
    f ∈ keys (bump t bs) ↔ f = t ∨ f ∈ keys bs := by
  induction bs with
  | nil => simp [keys, bump]
  | cons e bs ih =>
    rcases e with ⟨g,n⟩
    simp only [bump, keys, List.map_cons, List.mem_cons] at *
    split <;> simp_all <;> grind

private theorem nodup_bump (t : Frame) (bs : Bins) (ok : (keys bs).Nodup) :
    (keys (bump t bs)).Nodup := by
  induction bs with
  | nil => simp [keys, bump]
  | cons e bs ih =>
    rcases e with ⟨g,n⟩
    change (g :: keys bs).Nodup at ok
    rw [List.nodup_cons] at ok
    rw [bump]
    split
    · exact List.nodup_cons.mpr ok
    · change (g :: keys (bump t bs)).Nodup
      rw [List.nodup_cons, keys_bump]
      exact ⟨fun h => h.elim (fun e => by subst g; simp_all) ok.1, ih ok.2⟩

private theorem keys_group (t : Frame) (ts : List Frame) :
    t ∈ keys (groupFrames ts) ↔ t ∈ ts := by
  induction ts with
  | nil => simp [keys, groupFrames]
  | cons g ts ih => rw [groupFrames, keys_bump, ih, List.mem_cons]

private theorem nodup_group (ts : List Frame) : (keys (groupFrames ts)).Nodup := by
  induction ts with
  | nil => exact List.nodup_nil
  | cons g ts ih => exact nodup_bump g _ ih

private theorem new_count (t : Frame) (n : Nat) (bs : Bins) (nd : (keys bs).Nodup)
    (h : (t,n) ∈ bump t bs) :
    (t ∉ keys bs ∧ n = 1) ∨ ∃ k, (t,k) ∈ bs ∧ n = k+1 := by
  induction bs with
  | nil => simpa [bump, keys] using h
  | cons e bs ih =>
    rcases e with ⟨g,k⟩
    change (g :: keys bs).Nodup at nd
    rw [List.nodup_cons] at nd
    rw [bump] at h
    split at h
    · rename_i eq
      have e := beq_iff_eq.mp eq
      subst g
      rcases List.mem_cons.mp h with e | m
      · exact .inr ⟨k, .head _, congrArg Prod.snd e⟩
      · exact False.elim (nd.1 (List.mem_map_of_mem m))
    · rename_i ne
      have diff : t ≠ g := by simpa using ne
      rcases List.mem_cons.mp h with e | m
      · exact False.elim (diff (congrArg Prod.fst e))
      · rcases ih nd.2 m with a | ⟨j,b,hj⟩
        · exact .inl ⟨fun x => (List.mem_cons.mp x).elim diff a.1, a.2⟩
        · exact .inr ⟨j,List.mem_cons_of_mem _ b,hj⟩

private theorem other_count (t f : Frame) (n : Nat) (bs : Bins) (diff : f ≠ t)
    (h : (f,n) ∈ bump t bs) : (f,n) ∈ bs := by
  induction bs with
  | nil => simp [bump, diff] at h
  | cons e bs ih =>
    rcases e with ⟨g,k⟩
    rw [bump] at h
    split at h
    · rename_i eq
      have e := beq_iff_eq.mp eq
      subst g
      exact .tail _ ((List.mem_cons.mp h).resolve_left (fun a => diff (congrArg Prod.fst a)))
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right ih)

private theorem correct_count (ts : List Frame) (t : Frame) (n : Nat)
    (h : (t,n) ∈ groupFrames ts) : n = ts.count t := by
  induction ts generalizing n with
  | nil => cases h
  | cons f ts ih =>
    rw [groupFrames] at h
    rw [List.count_cons]
    by_cases e : t = f
    · subst f
      simp only [beq_self_eq_true, ite_true]
      rcases new_count t n _ (nodup_group _) h with ⟨absent,eq⟩ | ⟨j,mem,eq⟩
      · rw [List.count_eq_zero.mpr (fun k => absent ((keys_group _ _).mpr k)),eq]
      · rw [eq, ih _ mem]
    · rw [ite_eq_right (fun k => e (beq_iff_eq.mp k).symm), Nat.add_zero]
      exact ih _ (other_count _ _ _ _ e h)

-- Extend each distinct head with its own duplicate-free list of tails.
private def extend {α : Type} (xs : List α) (tail : α → List (List α)) :=
  xs.flatMap fun t => (tail t).map (t :: ·)

private theorem mem_extend {α : Type} (xs : List α) (tail : α → List (List α))
    (t : α) (rest : List α) :
    t :: rest ∈ extend xs tail ↔ t ∈ xs ∧ rest ∈ tail t := by
  simp [extend]

private theorem extend_nodup {α : Type} (xs : List α) (tail : α → List (List α))
    (hx : xs.Nodup) (ht : ∀ t, (tail t).Nodup) : (extend xs tail).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro t _
    exact List.pairwise_map.mpr ((ht t).imp (fun h e => h (List.cons.inj e).2))
  · apply List.Pairwise.imp _ hx
    intro a b diff u hu v hv e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact diff (List.cons.inj e).1

def options (s t : Frame) := (List.finRange 18).filter fun i => advance s i == t

private theorem choices (s t : Frame) :
    ((List.finRange 18).map (advance s)).count t = (options s t).length := by
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  rfl

private theorem bin_spec (s t : Frame) (n : Nat) :
    (t,n) ∈ children s ↔ 0 < (options s t).length ∧ n = (options s t).length := by
  rw [← choices, List.count_pos_iff, ← keys_group]
  refine ⟨fun h => ⟨List.mem_map_of_mem h, correct_count _ _ _ h⟩, ?_⟩
  rintro ⟨h,rfl⟩
  obtain ⟨⟨u,m⟩,hu,eq⟩ := List.mem_map.mp h
  change u = t at eq
  subst u
  rw [← correct_count _ _ _ hu]
  exact hu

def explanations : Frame → List Frame → List (List D)
  | _, [] => [[]]
  | s, t :: rest => extend (options s t) fun _ => explanations t rest

theorem explanations_nodup (s : Frame) (ts : List Frame) :
    (explanations s ts).Nodup := by
  induction ts generalizing s with
  | nil => simp [explanations]
  | cons t ts ih =>
    have h : (List.finRange 18).Nodup := by decide +kernel
    exact extend_nodup _ _ (List.Pairwise.filter _ h) (fun _ => ih t)

theorem explains (s : Frame) (ts : List Frame) (p : List D) :
    p ∈ explanations s ts ↔ film s p = ts := by
  induction ts generalizing p s with
  | nil => cases p <;> simp [explanations, film]
  | cons t ts ih =>
    cases p with
    | nil => simp [explanations, extend, film, List.mem_flatMap]
    | cons i p =>
      rw [explanations, mem_extend, ih, film]
      simp [options]
      grind

def weight (s : Frame) (ts : List Frame) := (explanations s ts).length

theorem weight_step (s t : Frame) (ts : List Frame) :
    weight s (t :: ts) = (options s t).length * weight t ts := by
  simp only [weight, explanations, extend, List.length_flatMap, List.length_map]
  induction (options s t) with
  | nil => simp
  | cons i l ih => simp [ih,Nat.add_mul, Nat.add_comm]

-- In solo mode, keep only steps with one possible instruction.
def allowed (solo : Bool) (s : Frame) :=
  keys ((children s).filter fun e => !(solo && e.2 != 1))

theorem allowed_nodup (solo : Bool) (s : Frame) : (allowed solo s).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.filter _ (List.pairwise_map.mp (nodup_group _))

private theorem allowed_iff (solo : Bool) (s t : Frame) :
    t ∈ allowed solo s ↔ 0 < (options s t).length ∧
      (solo = true → (options s t).length = 1) := by
  unfold allowed keys
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨u,n⟩,e,h⟩
    change u = t at h
    subst u
    obtain ⟨mem, keep⟩ := List.mem_filter.mp e
    obtain ⟨pos,rfl⟩ := (bin_spec _ _ _).mp mem
    exact ⟨pos, by cases solo <;> simp_all⟩
  · rintro ⟨pos,keep⟩
    exact ⟨(t,(options s t).length), List.mem_filter.mpr
      ⟨(bin_spec _ _ _).mpr ⟨pos,rfl⟩,by cases solo <;> simp_all⟩, rfl⟩

def inventory (solo : Bool) : Nat → Frame → List (List Frame)
  | 0, _ => [[]]
  | k+1, s => extend (allowed solo s) (inventory solo k)

theorem inventory_nodup (solo : Bool) (k : Nat) (s : Frame) :
    (inventory solo k s).Nodup := by
  induction k generalizing s with
  | zero => simp [inventory]
  | succ k ih => exact extend_nodup _ _ (allowed_nodup _ _) ih

theorem inventory_length (solo : Bool) (k : Nat) (s : Frame) :
    (inventory solo k s).length = countFilms solo k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [inventory, countFilms]
    simp only [extend, List.length_flatMap, List.length_map, ih, allowed, keys]
    induction (children s) with
    | nil => rfl
    | cons e es hs =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      cases (solo && e.2 != 1) <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.sum_cons, hs, Nat.zero_add]

private theorem product (solo : Bool) (m n : Nat) :
    (0 < m ∧ (solo = true → m = 1)) ∧ (0 < n ∧ (solo = true → n = 1)) ↔
    0 < m*n ∧ (solo = true → m*n = 1) := by
  constructor
  · rintro ⟨⟨hm,sm⟩,hn,sn⟩
    exact ⟨Nat.mul_pos hm hn, fun h => by rw [sm h, sn h]⟩
  · rintro ⟨pos,one⟩
    have h := mt Nat.mul_eq_zero.mpr (Nat.ne_of_gt pos)
    exact ⟨⟨by omega,fun q => Nat.eq_one_of_mul_eq_one_right (one q)⟩,
           ⟨by omega,fun q => Nat.eq_one_of_mul_eq_one_left (one q)⟩⟩

theorem inventory_iff (solo : Bool) (k : Nat) (s : Frame) (ts : List Frame) :
    ts ∈ inventory solo k s ↔
      ts.length = k ∧ 0 < weight s ts ∧ (solo = true → weight s ts = 1) := by
  induction k generalizing s ts with
  | zero => cases ts <;> simp [inventory, weight, explanations]
  | succ k ih =>
    cases ts with
    | nil => simp [inventory, extend, List.mem_flatMap]
    | cons t ts =>
      rw [inventory, mem_extend, allowed_iff, ih, weight_step, List.length_cons,
        Nat.succ.injEq, ← product]
      exact and_left_comm

private theorem le_fold {α : Type} (f : α → Nat) (xs : List α) (x : α) (h : x ∈ xs) :
    f x ≤ (xs.map f).foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hy
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hy) (Nat.le_max_right _ _)

theorem weight_le (s : Frame) (ts : List Frame) : weight s ts ≤ most ts.length s := by
  induction ts generalizing s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [weight_step, List.length_cons, most]
    by_cases pos : (options s t).length > 0
    · have h := (bin_spec s t _).mpr ⟨pos,rfl⟩
      exact Nat.le_trans (Nat.mul_le_mul_left _ (ih t))
        (le_fold (fun e : Frame × Nat => e.2 * most ts.length e.1) _ _ h)
    · simp [Nat.eq_zero_of_not_pos pos]

end Wisp.Films
