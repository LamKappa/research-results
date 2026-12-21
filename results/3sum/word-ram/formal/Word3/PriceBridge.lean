import Word3.PriceNumeric

/-! Three positive arms. The site charged in the conclusion is the same
site returned by the center-and-chord construction in the premise. -/
noncomputable section
namespace Word3.Price

def charge (a b c r s t : ℝ) :=
  (5309*a+5704*b+7580*c + (17728*r+37727*s+30617*t))/40000

def Delivers {Ω : Type} (A B C : ℝ) (r s t : Ω → ℝ) : Prop :=
  ∀ a b c i j k μ ν ρ : ℝ, A ≤ a → B ≤ b → C ≤ c →
    0 < i → 0 < j → 0 < k → 0 < μ → 0 < ν → 0 < ρ → μ+ν+ρ=1 →
    ∃ y, Geometry a b c i j k μ ν ρ (r y) (s y) (t y)

theorem price_reduced {Ω : Type} {x y z a b c i j k E u v w : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : 0 ≤ E) (hs : a+b+c = 2+E)
    (ei : i = 2*a-E) (ej : j = 2*b-E) (ek : k = 2*c-E)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h0 : 0 ≤ gap u v w) (h1 : 0 ≤ gap v w u) (h2 : 0 ≤ gap w u v)
    (masses : u*i+v*j+w*k = 1)
    (numeric : V a b c i j k u v w E * inv (u*i) (v*j) (w*k)
      ≤ (J x y z / den x y z)^2)
    (normal : J x y z / den x y z = 50948-(5309*a+5704*b+7580*c))
    {A B C : ℝ} (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c)
    {r s t : Ω → ℝ} (geo : Delivers A B C r s t) :
    ∃ o, charge A B C (r o) (s o) (t o) ≤ 12737/10000 := by
  obtain ⟨o, data⟩ := geo a b c i j k (u*i) (v*j) (w*k) ha hb hc hi hj hk
    (mul_pos hu hi) (mul_pos hv hj) (mul_pos hw hk) masses
  have varb := variance he hs ei ej ek hi hj hk hu hv hw h0 h1 h2 data
  have hcs := weighted_cs (mul_pos hu hi) (mul_pos hv hj) (mul_pos hw hk) (r o) (s o) (t o)
  have hbnd := hcs.trans ((mul_le_mul_of_nonneg_right varb
    (inv_pos (mul_pos hu hi) (mul_pos hv hj) (mul_pos hw hk)).le).trans numeric)
  have hJ := div_pos (gap_pos hx hy hz) (den_pos hx hy hz)
  have sum : 17728*r o + 37727*s o + 30617*t o ≤ J x y z / den x y z := by
    by_contra! h
    nlinarith only [hbnd, hJ, h]
  refine ⟨o, ?_⟩
  unfold charge
  linarith only [sum, normal, ha, hb, hc]

theorem placed {Ω : Type} {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {A B C : ℝ} (ha : A ≤ S x y z / den x y z) (hb : B ≤ S y z x / den x y z)
    (hc : C ≤ S z x y / den x y z) {r s t : Ω → ℝ} (geo : Delivers A B C r s t) :
    ∃ o, charge A B C (r o) (s o) (t o) ≤ 12737/10000 := by
  have hd := den_pos hx hy hz
  have hD := D_pos hx hy hz
  have h0 := div_pos (T_pos hx hy hz) hd
  have h1 := div_pos (T_pos hy hz hx) hd
  have h2 := div_pos (T_pos hz hx hy) hd
  have e0 : 0 ≤ excess x y z / den x y z := by unfold excess; positivity
  apply price_reduced (i := T x y z/den x y z) (j := T y z x/den x y z)
    (k := T z x y/den x y z) (u := c0 x y z) (v := c1 x y z) (w := c2 x y z)
    hx hy hz e0 _ _ _ _ h0 h1 h2 _ _ _ _ _ _ _ (test hx hy hz) _ ha hb hc geo
  · field_simp
    unfold S den excess
    ring
  · unfold T
    ring
  · unfold T excess
    ring
  · unfold T excess
    ring
  · unfold c0; positivity
  · unfold c1; positivity
  · unfold c2; positivity
  · unfold gap c0 c1 c2
    field_simp
    norm_num
    exact hd.le
  · unfold gap c0 c1 c2
    field_simp
    norm_num
    exact hd.le
  · unfold gap c0 c1 c2
    field_simp
    norm_num
    exact hd.le
  · unfold c0 c1 c2
    field_simp
    unfold D
    ring
  · unfold J
    field_simp

end Word3.Price
