import BOne.GainArc

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! No open component of failure can survive the mean inequality.
The secant infimum is allowed to jump at the endpoints. -/

def Covered (F : ℝ → ℝ → ℝ) :=
  Segment F ∧ ∀ x y, 0 ≤ x → x < y → y ≤ 1 →
    ∃ G, Segment G ∧ realized G ∧ ∀ t ∈ Icc (0:ℝ) 1, G t = F (mix x y t)

variable {F : ℝ → ℝ → ℝ} {a b : ℝ}
theorem closed_test (hf : Segment F) (ha : 0 < a) (hb : 0 < b) :
    IsClosed {t ∈ Icc (0:ℝ) 1 | test a b t ≤ psi F t} := by
  let z (h : ℝ) := {t ∈ Icc (0:ℝ) 1 | test a b t ≤ sec (F t) 1 h}
  have hc (h : ℝ) (hh : 0 < h) : IsClosed (z h) := by
    exact isClosed_Icc.isClosed_le (test_cont ha hb) ((g_cont hf hh).div_const h)
  have he : {t ∈ Icc (0:ℝ) 1 | test a b t ≤ psi F t} =
      ⋂ h ∈ Ioi (0:ℝ), z h := by
    ext t
    simp only [mem_iInter,mem_Ioi,z,mem_ofPred]
    constructor
    · rintro ⟨ht,h⟩ u hu
      exact ⟨ht,h.trans ((hf.1 t ht).below zero_le_one hu)⟩
    intro h
    refine ⟨(h _ one_pos).1,?_⟩
    unfold psi slopeR
    refine le_csInf ⟨_,⟨1,(one_pos : (0:ℝ)<1),rfl⟩⟩ ?_
    rintro _ ⟨r,hr,rfl⟩
    exact (h r hr).2
  rw [he]
  exact isClosed_biInter hc

theorem window {S : Set ℝ} (hs : IsClosed S) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : t ∉ S) :
    ∃ x y : ℝ, 0 ≤ x ∧ x < y ∧ y ≤ 1 ∧ x ∈ S ∧ y ∈ S ∧ ∀ z ∈ Ioo x y, z ∉ S := by
  have lo : IsCompact (Icc 0 t ∩ S) := isCompact_Icc.inter_right hs
  have hi : IsCompact (Icc t 1 ∩ S) := isCompact_Icc.inter_right hs
  obtain ⟨x,⟨hx,hx'⟩,xr⟩ := lo.exists_isMaxOn ⟨0,⟨le_rfl,ht.1⟩,h0⟩ continuousOn_id
  obtain ⟨y,⟨hy,hy'⟩,yl⟩ := hi.exists_isMinOn ⟨1,⟨ht.2,le_rfl⟩,h1⟩ continuousOn_id
  have he := hx.2.lt_of_ne (by rintro rfl;exact h hx')
  refine ⟨x,y,hx.1,he.trans_le hy.1,hy.2,hx',hy',fun z hz hh => ?_⟩
  rcases le_total z t with hle|hle
  · exact hz.1.not_ge (xr (show z ∈ Icc 0 t ∩ S from ⟨⟨hx.1.trans hz.1.le,hle⟩,hh⟩))
  exact hz.2.not_ge (yl (show z ∈ Icc t 1 ∩ S from ⟨⟨hle,hz.2.le.trans hy.2⟩,hh⟩))

theorem fill (q : Covered F) (ha : 0 < a) (hb : 0 < b)
    (h0 : 1/a^2 ≤ psi F 0) (h1 : 1/b^2 ≤ psi F 1)
    (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : test a b v ≤ psi F v := by
  let S := {t ∈ Icc (0:ℝ) 1 | test a b t ≤ psi F t}
  have he : 0 ∈ S := ⟨⟨le_rfl,zero_le_one⟩,by simpa [test,mix] using h0⟩
  have hu : 1 ∈ S := ⟨⟨zero_le_one,le_rfl⟩,by simpa [test,mix] using h1⟩
  by_contra bad
  obtain ⟨x,y,hx,hxy,hy,xs,ys,h⟩ := window (closed_test q.1 ha hb) he hu hv (by
    intro h;exact bad h.2)
  obtain ⟨G,hG,hR,hg⟩ := q.2 x y hx hxy hy
  apply exclude hG hR (mix_pos ha hb xs.1) (mix_pos ha hb ys.1)
  · have e : G 0 = F x := by simpa [mix] using hg 0 ⟨le_rfl,zero_le_one⟩
    unfold psi
    rw [e]
    exact xs.2
  · have e : G 1 = F y := by simpa [mix] using hg 1 ⟨zero_le_one,le_rfl⟩
    unfold psi
    rw [e]
    exact ys.2
  intro t ht
  have hm := mix_strict hxy ht
  have hn := h _ hm
  have hi : mix x y t ∈ Icc (0:ℝ) 1 := ⟨hx.trans hm.1.le,hm.2.le.trans hy⟩
  have bad' : psi F (mix x y t) < test a b (mix x y t) := lt_of_not_ge fun he => hn ⟨hi,he⟩
  have eq : test (mix a b x) (mix a b y) t = test a b (mix x y t) := by
    unfold test
    rw [show mix (mix a b x) (mix a b y) t = mix a b (mix x y t) by unfold mix;ring]
  rw [eq,psi,hg _ (Ioo_subset_Icc_self ht)]
  exact bad'

end BOne.Gain
