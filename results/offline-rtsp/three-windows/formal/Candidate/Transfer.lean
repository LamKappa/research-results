import Candidate.Stream

/-! Exact finite seeds and the pointwise and fixed-calendar guarantee
    predicates. This file proves transformations, not existence of a solver. -/
namespace OnlineRTSP

abbrev Seed (k : Nat) := Fin (2^k)
abbrev Policy (k : Nat) := {n : Nat} → Data n → Seed k → Calendar n → Log n

def sumOn {α : Type} (xs : List α) (f : α → Rat) : Rat :=
  xs.foldr (fun a c => f a + c) 0

theorem sumOn_congr {α : Type} (xs : List α) {f g : α → Rat} (eq : ∀ a ∈ xs, f a = g a) :
    sumOn xs f = sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change f a + sumOn l f = g a + sumOn l g
    rw [eq a (List.mem_cons_self ..),ih (fun b h => eq b (.tail _ h))]

theorem sumOn_mono {α : Type} (xs : List α) {f g : α → Rat} (le : ∀ a ∈ xs, f a ≤ g a) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => unfold sumOn;grind
  | cons a l ih =>
    change f a + sumOn l f ≤ g a + sumOn l g
    have u := le a (List.mem_cons_self ..)
    have v := ih (fun b h => le b (.tail _ h))
    exact Rat.le_trans ((Rat.add_le_add_right).mpr u) ((Rat.add_le_add_left).mpr v)

theorem sumOn_constant {α : Type} (xs : List α) (x : Rat) :
    sumOn xs (fun _ => x) = (xs.length : Rat)*x := by
  induction xs with
  | nil => simp only [List.length_nil,sumOn,List.foldr_nil];grind
  | cons a l ih =>
    change x + sumOn l (fun _ => x) = _
    rw [ih,List.length_cons,Rat.natCast_add]
    grind

def mean {k : Nat} (f : Seed k → Rat) : Rat :=
  sumOn (List.finRange (2^k)) f / ((2^k : Nat) : Rat)

theorem mean_mono {k : Nat} {f g : Seed k → Rat} (he : ∀ i, f i ≤ g i) : mean f ≤ mean g := by
  unfold mean
  have h := sumOn_mono (List.finRange (2^k)) (f:=f) (g:=g) (fun i _ => he i)
  have pos : 0 < ((2^k : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right h (by have := Rat.inv_pos.mpr pos;grind)

theorem mean_constant {k : Nat} (v : Rat) : mean (k:=k) (fun _ => v) = v := by
  unfold mean
  rw [sumOn_constant,List.length_finRange]
  have pos : 0 < ((2^k : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  rw [Rat.mul_comm _ v,Rat.mul_div_cancel (Rat.ne_of_gt pos)]

variable {k n : Nat}

def SoundOn (d : Data n) (f : Seed k → Calendar n → Log n) : Prop :=
  (∀ seed, Knows (f seed)) ∧ ∀ seed r, Valid r → Good d r (f seed r)

def spent (d : Data n) (f : Seed k → Calendar n → Log n)
    (r : Calendar n) (s : Seed k) := makespan d (f s r)

def BoundEach (d : Data n) (f : Seed k → Calendar n → Log n) (c : Rat) : Prop :=
  ∀ r, Valid r → ∀ s, spent d f r s ≤ c * OPT d r

def BoundMean (d : Data n) (f : Seed k → Calendar n → Log n) (c : Rat) : Prop :=
  ∀ r, Valid r → mean (spent d f r) ≤ c * OPT d r

def liftOn (d : Data n) (g : Seed k → Calendar n → Log n)
    (s : Seed k) (r : Calendar n) :=
  project d r (g s (shifted d r))

theorem liftOn_sound (d : Data n) {g : Seed k → Calendar n → Log n}
    (ok : SoundOn (shadow d) g) : SoundOn d (liftOn d g) := by
  constructor
  · intro seed r s validR validS t same
    have vr := shifted_nonneg d validR
    have vs := shifted_nonneg d validS
    have h₁ := ok.2 seed _ vr
    have h₂ := ok.2 seed _ vs
    have x := ok.1 seed _ _ vr vs t (shift_causal d same)
    have y := congrArg (legs (start n).site) x
    rw [legs_through h₁.1,legs_through h₂.1] at y
    exact transfer_prefix d same _ _ _ (good_flights h₁).1 (good_flights h₂).1 y
  · intro seed r vr
    exact (project_spec (ok.2 seed _ (shifted_nonneg d vr))).1

theorem liftOn_le (d : Data n) {g : Seed k → Calendar n → Log n}
    (ok : SoundOn (shadow d) g) (r : Calendar n) (hr : Valid r) (s : Seed k) :
    spent d (liftOn d g) r s ≤ spent (shadow d) g (shifted d r) s :=
  (project_spec (ok.2 s _ (shifted_nonneg d hr))).2

theorem liftOn_each (d : Data n) {g : Seed k → Calendar n → Log n}
    (ok : SoundOn (shadow d) g) {c : Rat} (h : BoundEach (shadow d) g c) :
    BoundEach d (liftOn d g) c := by
  intro r valid seed
  have b := h (shifted d r) (shifted_nonneg d valid) seed
  rw [OPT_shadow] at b
  exact Rat.le_trans (liftOn_le d ok r valid seed) b

theorem liftOn_mean (d : Data n) {g : Seed k → Calendar n → Log n}
    (ok : SoundOn (shadow d) g) {c : Rat} (h : BoundMean (shadow d) g c) :
    BoundMean d (liftOn d g) c := by
  intro r valid
  have b := h (shifted d r) (shifted_nonneg d valid)
  rw [OPT_shadow] at b
  exact Rat.le_trans (mean_mono (liftOn_le d ok r valid)) b

theorem sound_exec {d : Data n} {f : Seed k → Calendar n → Log n}
    (ok : SoundOn d f) (r : Calendar n) (hr : Valid r) (s : Seed k) :
    stream (f s) r 0 (n+calendarBits r+1) = some (f s r) :=
  realize_online (ok.2 s r hr) hr (ok.1 s)

def PointwiseTarget (p : Policy 0) : Prop :=
  ∀ {n} (d : Data n), SoundOn d (p d) ∧ BoundEach d (p d) (219/100)

def ExpectedTarget (p : Policy 256) : Prop :=
  ∀ {n} (d : Data n), SoundOn d (p d) ∧ BoundMean d (p d) (213/100)

def ZeroWork (d : Data n) : Prop := ∀ i, d.work i = 0

def liftPolicy (p : Policy k) : Policy k :=
  fun d => liftOn d (p (shadow d))

theorem transfer_D (p : Policy 0)
    (h : ∀ {n} (d : Data n), ZeroWork d → SoundOn d (p d) ∧ BoundEach d (p d) (219/100)) :
    PointwiseTarget (liftPolicy p) := by
  intro n d
  obtain ⟨ok,cost⟩ := h (shadow d) (shadow_work d)
  exact ⟨liftOn_sound d ok,liftOn_each d ok cost⟩

theorem transfer_R (p : Policy 256)
    (h : ∀ {n} (d : Data n), ZeroWork d → SoundOn d (p d) ∧ BoundMean d (p d) (213/100)) :
    ExpectedTarget (liftPolicy p) := by
  intro n d
  obtain ⟨ok,cost⟩ := h (shadow d) (shadow_work d)
  exact ⟨liftOn_sound d ok,liftOn_mean d ok cost⟩

end OnlineRTSP
