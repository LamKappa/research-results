import Std

/-!
Correctness of the pointwise part of one binary refinement. A point is
identified by its left offset. X and Y give the two terms at that point.
The sums specify responses, so the batched caller can replace each of them
by the corresponding entry of the prescribed product.
-/
namespace MinPlus.Diag

def score (X Y : Nat → Nat) (t i : Nat) :=
  X i / 2^t + Y i / 2^t

def Best (X Y : Nat → Nat) (b t p : Nat) : Prop :=
  p < b ∧ ∀ i, i < b → score X Y t i ≤ score X Y t p

def count (X Y : Nat → Nat) (b t p x y h c : Nat) : Int :=
  ((List.range b).map (fun i =>
   if score X Y (t+1) i = score X Y (t+1) p ∧
      X i / 2^t % 2 = x ∧ Y i / 2^t % 2 = y ∧ i / 2^h = c
   then (1 : Int) else 0)).sum

def choose (n00 n01 n10 n11 : Int) : Nat × Nat :=
  if 0 < n11 then (1,1) else if 0 < n10 then (1,0)
  else if 0 < n01 then (0,1) else if 0 < n00 then (0,0) else (1,1)

def step (c : Nat) (left : Int) : Nat :=
  if 0 < left then 2*c else 2*c+1

def recount (X Y : Nat → Nat) (b p : Nat) : Int :=
  ((List.range b).map (fun i =>
   if score X Y 0 i = score X Y 0 p then (1 : Int) else 0)).sum

def Hit (X Y : Nat → Nat) (b t p x y h c i : Nat) : Prop :=
  i < b ∧ score X Y (t+1) i = score X Y (t+1) p ∧
  X i / 2^t % 2 = x ∧ Y i / 2^t % 2 = y ∧ i / 2^h = c

def Inv (X Y : Nat → Nat) (b t p x y h c : Nat) : Prop :=
  Best X Y b (t+1) p ∧ ∃ i, Hit X Y b t p x y h c i ∧ Best X Y b t i

theorem indicator_length (l : List Nat) (P : Nat → Prop) [DecidablePred P] :
    (l.map fun i => if P i then (1:Int) else 0).sum =
      ((l.filter fun i => decide (P i)).length : Int) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : P a <;> simp [ha, ih] <;> omega

theorem indicator_stats (l : List Nat) (P : Nat → Prop) [DecidablePred P] :
    let s := (l.map fun i => if P i then (1:Int) else 0).sum
    0 ≤ s ∧ s ≤ l.length ∧ (0 < s ↔ ∃ i ∈ l, P i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    dsimp only at ih ⊢
    by_cases ha : P a
    · simp only [List.map_cons, List.sum_cons, ite_eq_left ha, List.length_cons]
      exact ⟨by omega, by omega, ⟨fun _ => ⟨a, by simp, ha⟩, fun _ => by omega⟩⟩
    · simp only [List.map_cons, List.sum_cons, ite_eq_right ha, Int.zero_add, List.length_cons]
      refine ⟨ih.1, by omega, ?_⟩
      rw [ih.2.2]
      constructor
      · exact fun ⟨i,hi,hpi⟩ => ⟨i, List.mem_cons_of_mem a hi, hpi⟩
      · rintro ⟨i,hi,hpi⟩
        rcases List.mem_cons.mp hi with rfl | hl
        · contradiction
        · exact ⟨i,hl,hpi⟩

variable {X Y : Nat → Nat} {b d t p x y h c i : Nat}

theorem score_zero (X Y : Nat → Nat) (i : Nat) :
    score X Y 0 i = X i + Y i := by simp [score]

theorem count_stats (X Y : Nat → Nat) (b t p x y h c : Nat) :
    0 ≤ count X Y b t p x y h c ∧ count X Y b t p x y h c ≤ b ∧
    (0 < count X Y b t p x y h c ↔ ∃ i, Hit X Y b t p x y h c i) := by
  simpa only [count, Hit, List.mem_range, List.length_range] using
    indicator_stats (List.range b) (fun i =>
      score X Y (t+1) i = score X Y (t+1) p ∧
      X i / 2^t % 2 = x ∧ Y i / 2^t % 2 = y ∧ i / 2^h = c)

theorem count_pos :
    0 < count X Y b t p x y h c ↔ ∃ i, Hit X Y b t p x y h c i :=
  (count_stats _ _ _ _ _ _ _ _ _).2.2

theorem refine_score (X Y : Nat → Nat) (t i : Nat) :
    score X Y t i =
      2 * score X Y (t+1) i + X i / 2^t % 2 + Y i / 2^t % 2 := by
  simp only [score, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

theorem Hit.eq (hi : Hit X Y b t p x y h c i) :
    score X Y t i = 2 * score X Y (t+1) p + x + y := by
  rw [refine_score, hi.2.1, hi.2.2.1, hi.2.2.2.1]

theorem seed (hb : 0 < b) (hX : ∀ i, i < b → X i < 2^t)
    (hY : ∀ i, i < b → Y i < 2^t) : Best X Y b t 0 := by
  refine ⟨hb, fun i hi => ?_⟩
  rw [score, Nat.div_eq_of_lt (hX i hi), Nat.div_eq_of_lt (hY i hi)]
  exact Nat.zero_le _

theorem choose_bits (n00 n01 n10 n11 : Int) :
    (choose n00 n01 n10 n11).1 < 2 ∧ (choose n00 n01 n10 n11).2 < 2 := by
  unfold choose
  repeat' first | split | decide

def selected (X Y : Nat → Nat) (b d t p : Nat) : Nat × Nat :=
  choose (count X Y b t p 0 0 d 0) (count X Y b t p 0 1 d 0)
         (count X Y b t p 1 0 d 0) (count X Y b t p 1 1 d 0)

theorem root_hit (hb : b ≤ 2^d) (hi : i < b)
    (hs : score X Y (t+1) i = score X Y (t+1) p) :
    0 < count X Y b t p (X i / 2^t % 2) (Y i / 2^t % 2) d 0 :=
  count_pos.mpr ⟨i, hi, hs, rfl, rfl, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hi hb)⟩

theorem no_two (hb : b ≤ 2^d)
    (h11 : ¬ 0 < count X Y b t p 1 1 d 0)
    (hi : i < b) (hs : score X Y (t+1) i = score X Y (t+1) p) :
    X i / 2^t % 2 + Y i / 2^t % 2 ≤ 1 := by
  have h := root_hit hb hi hs
  by_cases ht : X i / 2^t % 2 + Y i / 2^t % 2 ≤ 1
  · exact ht
  rw [show X i / 2^t % 2 = 1 by omega, show Y i / 2^t % 2 = 1 by omega] at h
  exact False.elim (h11 h)

theorem only_zero (hb : b ≤ 2^d)
    (h11 : ¬ 0 < count X Y b t p 1 1 d 0)
    (h10 : ¬ 0 < count X Y b t p 1 0 d 0)
    (h01 : ¬ 0 < count X Y b t p 0 1 d 0)
    (hi : i < b) (hs : score X Y (t+1) i = score X Y (t+1) p) :
    X i / 2^t % 2 = 0 ∧ Y i / 2^t % 2 = 0 := by
  have h := root_hit hb hi hs
  have hn := no_two hb h11 hi hs
  by_cases hx : X i / 2^t % 2 = 0
  · by_cases hy : Y i / 2^t % 2 = 0
    · exact ⟨hx,hy⟩
    · rw [hx, show Y i / 2^t % 2 = 1 by omega] at h
      exact False.elim (h01 h)
  · rw [show X i / 2^t % 2 = 1 by omega, show Y i / 2^t % 2 = 0 by omega] at h
    exact False.elim (h10 h)

theorem start_of (hp : Best X Y b (t+1) p)
    (hpos : 0 < count X Y b t p x y d 0)
    (hmax : ∀ i, i < b → score X Y (t+1) i = score X Y (t+1) p →
      X i / 2^t % 2 + Y i / 2^t % 2 ≤ x + y) :
    Inv X Y b t p x y d 0 := by
  obtain ⟨i,hi⟩ := count_pos.mp hpos
  refine ⟨hp, i, hi, hi.1, fun j hj => ?_⟩
  rw [hi.eq, refine_score]
  rcases Nat.eq_or_lt_of_le (hp.2 j hj) with he | hl
  · have := hmax j hj he
    omega
  · omega

theorem start (hb : b ≤ 2^d) (hp : Best X Y b (t+1) p) :
    Inv X Y b t p (selected X Y b d t p).1 (selected X Y b d t p).2 d 0 := by
  unfold selected choose
  split
  next h11 => exact start_of hp h11 (by intros; omega)
  next h11 =>
    split
    next h10 => exact start_of hp h10 (fun _ hi hs => no_two hb h11 hi hs)
    next h10 =>
      split
      next h01 => exact start_of hp h01 (fun _ hi hs => no_two hb h11 hi hs)
      next h01 =>
        have h00 := root_hit hb hp.1 (rfl : score X Y (t+1) p = _)
        have hz := only_zero hb h11 h10 h01 hp.1 rfl
        rw [hz.1, hz.2] at h00
        rw [ite_eq_left h00]
        apply start_of hp h00
        intro i hi hs
        have := only_zero hb h11 h10 h01 hi hs
        omega

theorem descend (hin : Inv X Y b t p x y (h+1) c) :
    Inv X Y b t p x y h (step c (count X Y b t p x y h (2*c))) := by
  obtain ⟨hp,i,hi,hbest⟩ := hin
  unfold step
  split
  next hl =>
    obtain ⟨j,hj⟩ := count_pos.mp hl
    refine ⟨hp,j,hj,hj.1,fun k hk => ?_⟩
    rw [hj.eq, ← hi.eq]
    exact hbest.2 k hk
  next hl =>
    refine ⟨hp,i,⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,?_⟩,hbest⟩
    have he := hi.2.2.2.2
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at he
    have hn : i / 2^h ≠ 2*c := fun hc =>
      hl (count_pos.mpr ⟨i,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hc⟩)
    omega

theorem finish (hin : Inv X Y b t p x y 0 c) : Best X Y b t c := by
  obtain ⟨_,i,hi,hbest⟩ := hin
  have he : i = c := by simpa using hi.2.2.2.2
  exact he ▸ hbest

theorem Inv.lt (hin : Inv X Y b t p x y h c) : c < b := by
  obtain ⟨_,i,hi,_⟩ := hin
  rw [← hi.2.2.2.2]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi.1

def recover (X Y : Nat → Nat) (b t p x y : Nat) : Nat → Nat → Nat
  | 0, c => c
  | h+1, c => recover X Y b t p x y h (step c (count X Y b t p x y h (2*c)))

theorem recover_best (hin : Inv X Y b t p x y h c) :
    Best X Y b t (recover X Y b t p x y h c) := by
  induction h generalizing c with
  | zero => exact finish hin
  | succ h ih => exact ih (descend hin)

def update (X Y : Nat → Nat) (b d t p : Nat) : Nat :=
  let xy := selected X Y b d t p
  recover X Y b t p xy.1 xy.2 d 0

theorem update_best (hb : b ≤ 2^d) (hp : Best X Y b (t+1) p) :
    Best X Y b t (update X Y b d t p) :=
  recover_best (start hb hp)

theorem recount_eq (X Y : Nat → Nat) (b p : Nat) :
    recount X Y b p = ((List.range b).map fun i =>
      if X i + Y i = X p + Y p then (1 : Int) else 0).sum := by
  simp only [recount, score_zero]

theorem recount_length (X Y : Nat → Nat) (b p : Nat) :
    recount X Y b p = (((List.range b).filter fun i =>
      decide (X i + Y i = X p + Y p)).length : Int) := by
  rw [recount_eq]
  exact indicator_length (List.range b) (fun i => X i + Y i = X p + Y p)

theorem recount_stats (hp : p < b) (X Y : Nat → Nat) :
    0 < recount X Y b p ∧ recount X Y b p ≤ b := by
  rw [recount_eq]
  have hs := indicator_stats (List.range b) (fun i => X i + Y i = X p + Y p)
  exact ⟨hs.2.2.mpr ⟨p, List.mem_range.mpr hp, rfl⟩,
    by simpa only [List.length_range] using hs.2.1⟩

end MinPlus.Diag
