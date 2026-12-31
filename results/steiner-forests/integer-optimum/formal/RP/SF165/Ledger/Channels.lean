import RP.SF165.Ledger.Money

namespace R65.Ledger
noncomputable section
open scoped Classical

/-- The first and second prices are gross, prior to charging a universal
rebate (base) and a second allowance on the skipped multiple occurrences. -/
structure Channel where
  first : ℚ
  second : ℚ
  base : ℚ
  high : ℚ

namespace Channel
def due (p : Channel) (f q : ℚ) :=
  (f-min q f)*p.first + min q f*p.second - p.base - Rate.spare f q*(p.high-p.base)

def line (p : Channel) (x q : ℚ) :=
  x*p.first+(x*q)*(p.second-p.first)-p.base-(q-x*q)*(p.high-p.base)

structure Sound (p : Channel) : Prop where
  nn : 0 ≤ p.first
  more : p.first ≤ p.second
  later : p.base ≤ p.high

theorem piece {p : Channel} {x q e r : ℚ}
    (hx : x=0 ∨ x=1) (hq : q=0 ∨ q=1)
    (h₁ : x=1 → q=0 → e=p.first-p.base+r)
    (h₂ : x=1 → q=1 → e=p.second-p.base+r)
    (h₀ : x=0 → e=0)
    (hb : p.base ≤ r) (hy : q=1 → p.high ≤ r) :
    e-r ≤ p.line x q := by
  unfold line
  rcases hx with rfl|rfl <;> rcases hq with rfl|rfl
  · rw [h₀ rfl]
    linarith only [hb]
  · rw [h₀ rfl]
    linarith only [hy rfl]
  · rw [h₁ rfl rfl]
    linarith
  rw [h₂ rfl rfl]
  linarith

theorem price {p : Channel} (h : p.Sound) {x z q f y : ℚ}
    (hx : x ≤ f*y) (hz : z ≤ x) (hq : z ≤ q*y) (hy : 0≤y) :
    x*p.first+z*(p.second-p.first)-p.base*y-(q*y-z)*(p.high-p.base) ≤ p.due f q*y := by
  have h₀ : z ≤ min q f*y := by
    rw [min_mul_of_nonneg _ _ hy]
    exact le_min hq (hz.trans hx)
  have h₁ : Rate.spare f q*y ≤ q*y-z := by
    rw [Rate.spare,max_mul_of_nonneg _ _ hy,zero_mul,sub_mul]
    exact max_le (sub_nonneg.mpr hq) (by linarith only [hz,hx])
  unfold due
  linarith only [mul_le_mul_of_nonneg_right hx h.nn,
    mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr h.more),
    mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h.later)]

open Rate
def tierB (A : Plan) (s : ℚ) (v : Bool) : Channel :=
  ⟨B1 s v A,B2 v A,A.rho,psi s A⟩
def tierE (A : Plan) (s : ℚ) (v : Bool) : Channel :=
  ⟨E1 s v A,E2 v A,A.rho,psi s A⟩
def held (A : Plan) (s x : ℚ) : Channel :=
  ⟨A.half+A.J+x,A.half+A.J+x,A.rho,psi s A⟩
def cap (A : Plan) : Channel :=
  ⟨A.half+A.L,A.half+A.L+(A.z/2-A.rho),0,0⟩

variable {k : Role} {A : Plan} {s x : ℚ} {v : Bool}

theorem ordinary (hp : Permits k A) : (cap A).Sound := by
  have hx := limits hp
  refine ⟨add_nonneg hx.low hx.L,le_add_of_nonneg_right ?_,le_rfl⟩
  linarith only [hx.le_far,hx.far_edge]

theorem muted (hp : Permits k A) (hs : 0 ≤ s) (hx : 0 ≤ x) : (held A s x).Sound :=
  ⟨add_nonneg (add_nonneg (limits hp).low (limits hp).J) hx,le_rfl,(hp.floors hs).2⟩

theorem paid_B (hp : Permits k A) (hs : 0 ≤ s) : (tierB A s v).Sound := by
  have hx := (limits hp).low
  have h₀ := (hp.A_order hs v).1
  exact ⟨((div_nonneg hx (by norm_num)).trans h₀).trans (le_max_left ..),
    (hp.BE_order hs v).1,(hp.floors hs).2⟩

theorem paid_E (hp : Permits k A) (hs : 0 ≤ s) : (tierE A s v).Sound := by
  have hx := (limits hp).low
  have h₀ := (hp.A_order hs v).1
  have hw : A1 s v A ≤ E1 s v A := by
    unfold E1
    split
    · exact le_rfl
    exact le_max_left ..
  exact ⟨((div_nonneg hx (by norm_num)).trans h₀).trans hw,
    (hp.BE_order hs v).2,(hp.floors hs).2⟩

end Channel
end
end R65.Ledger
