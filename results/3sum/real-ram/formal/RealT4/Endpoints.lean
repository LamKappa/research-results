import RealT4.MetricLaw

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered

/-- The second field stores (virtual?, positive direction?). -/
abbrev Mark := Pt × (Bool × Bool) × ℝ
def actual (x : Pt) : Mark := (x,(false,false),0)
def ghost (x : Pt) (f : Bool) (t : ℝ) : Mark := (x,(true,f),t)

def sign (f : Bool) (z : ℝ) := if f then z else -z
def toward (g : Grid) (c x : Pt) (f : Bool) (t : ℝ) :=
  if f then value g c x + 6*t else value g c x - 6*t
def coordinate (g : Grid) (c : Pt) (e : Mark) :=
  if e.2.1.1 then toward g c e.1 e.2.1.2 e.2.2 else value g c e.1

def beyond (g : Grid) (c : Pt) (f : Bool) (x y : Pt) :=
  sign f (value g c x) < sign f (value g c y)
instance (g : Grid) (c : Pt) (f : Bool) (x y : Pt) : Decidable (beyond g c f x y) :=
  inferInstanceAs (Decidable (sign f (value g c x) < sign f (value g c y)))

def bridge (g : Grid) (a : Axis) (c x : Pt) (f : Bool) (t : ℝ) (y : Pt) :=
  decide (beyond g c f x y ∧ 2*t < dist g a c x y ∧ dist g a c x y ≤ 8*t)
def noBridge (g : Grid) (a : Axis) (c x : Pt) (f : Bool) (t : ℝ) :=
  ∀ y, fine (side g) y → bridge g a c x f t y=false

def indicator (P : Prop) [Decidable P] : ℤ := if P then 1 else 0
def ray (g : Grid) (a : Axis) (c x y : Pt) (t : ℝ) : ℤ :=
  indicator (value g c x < value g c y ∧ dist g a c x y ≤ t)
def toLeft (closed : Bool) (x y : ℝ) :=
  if closed then indicator (x ≤ y) else indicator (x < y)

/-- One actual anchor per expression. No reference to a previous virtual cut. -/
def prefixAt (g : Grid) (a : Axis) (c : Pt) (e : Mark) (p : Pt) (closed : Bool) : ℤ :=
  if e.2.1.1 then
    if e.2.1.2 then indicator (value g c p ≤ value g c e.1) + ray g a c e.1 p (8*e.2.2)
    else indicator (value g c p < value g c e.1) - ray g a c p e.1 (8*e.2.2)
  else toLeft closed (value g c p) (value g c e.1)

def Certified (g : Grid) (a : Axis) (c : Pt) (e : Mark) :=
  fine (side g) e.1 ∧ 0 ≤ e.2.2 ∧
    ∀ p, fine (side g) p → ∀ b, prefixAt g a c e p b = toLeft b (value g c p) (coordinate g c e)

variable {g : Grid} {a : Axis} {c x y : Pt} {t : ℝ} {f : Bool}

@[simp] theorem real_val (g : Grid) (c x : Pt) : coordinate g c (actual x)=value g c x := rfl
@[simp] theorem fake_val (g : Grid) (c x : Pt) (f : Bool) (t : ℝ) :
    coordinate g c (ghost x f t)=toward g c x f t := rfl

theorem cert_real (a : Axis) (c : Pt) (hx : fine (side g) x) : Certified g a c (actual x) :=
  ⟨hx,le_rfl,fun _ _ _ => rfl⟩

theorem bridge_iff :
    bridge g a c x f t y=true ↔
      beyond g c f x y ∧ 2*t < dist g a c x y ∧ dist g a c x y ≤ 8*t :=
  by simp [bridge]

theorem gap_bounds (v : Valid g a c) (hx : fine (side g) x) (hy : fine (side g) y)
    (_ht : 0 < t) (none : noBridge g a c x f t) :
    (sign f (value g c y) ≤ sign f (value g c x) ∨
      (beyond g c f x y ∧ dist g a c x y ≤ 8*t ∧
        sign f (value g c y) ≤ sign f (value g c x) + 4*t) ∨
      (beyond g c f x y ∧ 8*t < dist g a c x y ∧
        sign f (value g c x) + 8*t < sign f (value g c y))) := by
  rcases le_or_gt (sign f (value g c y)) (sign f (value g c x)) with e|e
  · exact Or.inl e
  right
  rcases le_or_gt (dist g a c x y) (8*t) with h|h
  · have hl : dist g a c x y ≤ 2*t := by
      by_contra h₁
      have hp := bridge_iff.mpr (show beyond g c f x y ∧ 2*t < dist g a c x y ∧
        dist g a c x y ≤ 8*t from ⟨e,lt_of_not_ge h₁,h⟩)
      rw [none y hy] at hp
      contradiction
    have heu := v.dist_le hx hy hl
    refine Or.inl ⟨e,h,?_⟩
    cases f <;> simp [sign] <;>linarith
  · have hb := (v.law hx hy).2.1
    refine Or.inr ⟨e,h,?_⟩
    cases f
    · change -value g c x < -value g c y at e
      rw [abs_of_nonpos (show value g c y-value g c x≤0 by linarith)] at hb
      simp [sign]; linarith
    · change value g c x < value g c y at e
      rw [abs_of_nonneg (show 0≤value g c y-value g c x by linarith)] at hb
      simp [sign]; linarith

theorem ghost_empty (v : Valid g a c) (hx : fine (side g) x) (hy : fine (side g) y)
    (ht : 0 < t) (none : noBridge g a c x f t) :
    value g c y ≠ toward g c x f t := by
  have h := gap_bounds v hx hy ht none
  cases f <;> simp only [sign,toward,Bool.false_eq_true,ite_false,ite_true] at * <;>
    rcases h with h|⟨_,_,h⟩|⟨_,_,h⟩ <;> linarith

theorem cert_fake (v : Valid g a c) (hx : fine (side g) x) (ht : 0<t)
    (none : noBridge g a c x f t) : Certified g a c (ghost x f t) := by
  refine ⟨hx,ht.le,?_⟩
  intro y hy b
  have h := gap_bounds v hx hy ht none
  have he := dist_symm g a c y x
  cases f <;> cases b <;>
    simp only [ghost,prefixAt,coordinate,toward,toLeft,indicator,ray,Bool.false_eq_true,ite_true,
      ite_false,beyond,sign] at h ⊢ <;>
    rcases h with h|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    split_ifs <;> first | linarith | grind

end RealT4.Det
