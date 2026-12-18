import RP.SF85.Farthest
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

def creditAt (K : Finset E) (f : E → V) (x : V) :=
  g.bill (K.filter (fun e => f e=x))

def supportCash (K : Finset E) (x : V) :=
  g.creditAt K (g.streetRoot K) x + g.creditAt K (g.twig K) x

omit [DecidableEq E] in
theorem credit_sum (K : Finset E) (f : E → V) :
    (∑ x,g.creditAt K f x)=g.bill K :=
  sum_fiberwise_of_maps_to (s:=K) (g:=f) (t:=univ) (fun _ _ => mem_univ _) _

theorem cash_sum (K : Finset E) : (∑ x,g.supportCash K x) = 2*g.bill K := by
  simp only [supportCash,sum_add_distrib,credit_sum,two_mul]

theorem cash_nn (K : Finset E) (x : V) : 0 ≤ g.supportCash K x :=
  add_nonneg (g.bill_nn _) (g.bill_nn _)

theorem root_receipt (hw : g.walk K x y) :
    g.bill (g.path K x y) ≤ g.supportCash K (g.trunk K x) := by
  have hs : g.path K x y ⊆ K.filter (fun e => g.streetRoot K e=g.trunk K x) :=
    fun _ hi => mem_filter.mpr ⟨g.path_sub _ _ _ hi,g.same_root hi hw⟩
  exact (g.bill_mono hs).trans (le_add_of_nonneg_right (g.bill_nn _))

theorem outer_receipt (hf : g.forest K) (he : g.branch K a e)
    (ha : g.trunk K a=a) (hx : x ∈ g.face K a e) :
    g.toward K (g.tip K a e) x ≤ g.supportCash K (g.twig K e) := by
  have hs : g.path K (g.tip K a e) (g.twig K e) ⊆ K.filter (fun i =>
      g.twig K i=g.twig K e) :=
    fun _ hi => mem_filter.mpr ⟨g.path_sub _ _ _ hi,g.inherits_award hf he ha hi⟩
  have hb := g.tip_award hf he ha
  have h₁ := g.interior_tip hf he hx
  have h₂ := g.interior_tip hf he hb.inside
  have ht : g.toward K (g.tip K a e) x ≤ g.toward K (g.tip K a e) (g.twig K e) :=
    by linarith only [h₁,h₂,hb.high x hx]
  exact ht.trans ((g.bill_mono hs).trans (le_add_of_nonneg_left (g.bill_nn _)))

theorem inside_face (hf : g.forest K)
    (he : e ∈ g.crossingSet K (tag U))
    (hs : g.width K (tag U)≤1) (ha : a ∉ U)
    (hx : g.walk K x a) : x ∈ U ↔ x ∈ g.face K a e := by
  have hc : g.closed (K.erase e) (tag U) := by
    intro i hi
    obtain ⟨hn,h₁⟩ := mem_erase.mp hi
    apply sub_eq_zero.mp
    by_contra h
    exact hn (card_le_one.mp hs _ (mem_filter.mpr ⟨h₁,h⟩) _ he)
  have hm := mem_filter.mp he
  rw [g.face_path hx,g.test_path hf (g.walk_symm hx) hc hm.2,Ne,tagged]
  simp [ha]

theorem pay_large (hf : g.forest K) (hs : g.width K (tag U)≤1)
    (hw : g.walk K x y) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ v ∈ U, g.bill (g.path K x y) ≤ 2*g.supportCash K v := by
  let a := g.trunk K x
  by_cases ha : a ∈ U
  · exact ⟨_,ha,(g.root_receipt hw).trans
      (le_mul_of_one_le_left (g.cash_nn ..) (by norm_num))⟩
  have hh : g.walk K x a := g.trunk_here ..
  have hh' := g.walk_trans (g.walk_symm hw) hh
  have hn : ¬g.closed K (tag U) :=
    fun h => ha ((tagged.mp (g.walk_const hh h)).mp hx)
  obtain ⟨e,he,hj⟩ := g.witness_cross hn
  have h₀ : e ∈ g.crossingSet K (tag U) := mem_filter.mpr ⟨he,hj⟩
  have h1 := (g.inside_face hf h₀ hs ha hh).mp hx
  have h2 := (g.inside_face hf h₀ hs ha hh').mp hy
  have h3 := g.path_origin (g.walk_symm hh) ((g.face_path hh).mp h1)
  have h4 := (g.trunk_common hh).symm
  have h5 := (g.tip_award hf h3 h4).inside
  refine ⟨g.twig K e,(g.inside_face hf h₀ hs ha (g.in_face.mp h5).1).mpr h5,?_⟩
  have ht := (g.bill_mono (g.path_triangle K x (g.tip K a e) y)).trans (g.union_le ..)
  rw [g.path_symm K x (g.tip K a e)] at ht
  have h₁ := g.outer_receipt hf h3 h4 h1
  have h₂ := g.outer_receipt hf h3 h4 h2
  unfold toward at h₁ h₂
  linarith only [ht,h₁,h₂]
end
end R85.Net

