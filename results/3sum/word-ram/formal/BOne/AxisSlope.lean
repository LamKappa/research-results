import BOne.AxisOpposite

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Infinitesimal insertion as a decreasing limit. -/
variable {X K : Type} [MetricSpace X] [Field K] (A : Prices.Atlas K X)
    {S U V : Finset X} (T : ConeData X)

def inc (S : Finset X) (x : X) := Diagonal.cost A (insert x S) - Diagonal.cost A S

theorem inc_nonneg (S : Finset X) (x : X) : 0 ≤ inc A S x :=
  sub_nonneg.mpr (Diagonal.mono_cost _ (subset_insert _ _))

theorem dec (disc : Disciplined A) (hS : S.Nonempty) (hle : S ⊆ U) (x : X) :
    inc A U x ≤ inc A S x := by
  obtain ⟨P,hP⟩ := disc
  have h := P.join (A:=insert x S) (B:=U) hS (subset_insert _ _) hle
  rw [hP,insert_union,union_eq_right.mpr hle] at h
  unfold inc
  linarith only [h]

theorem inc_near (disc : Disciplined A) (x : X) {y : X} (hy : y ∈ S) :
    inc A S x ≤ dist x y := by
  have h := dec A disc (singleton_nonempty _) (singleton_subset_iff.mpr hy) x
  obtain ⟨P,hP⟩ := disc
  have e := P.single y
  rw [hP] at e
  unfold inc at h ⊢
  rwa [Diagonal.pair,e,sub_zero] at h

theorem transport (disc : Disciplined A) (S : Finset X) (x y : X) :
    Diagonal.cost A (insert x S) - Diagonal.cost A (insert y S) ≤ dist x y := by
  have h := inc_near A disc x (mem_insert_self y S)
  have hh := Diagonal.mono_cost A (insert_subset_insert x (subset_insert y S))
  unfold inc at h
  linarith only [h,hh]

theorem diminish (disc : Disciplined A) (hS : S.Nonempty) (hle : ∀ z ∈ S, Reach U z)
    (x : X) : inc A U x ≤ inc A S x := by
  have h := dec A disc hS (show S ⊆ U ∪ S from subset_union_right) x
  have h2 := Diagonal.mono_cost A (insert_subset_insert x (show U ⊆ U ∪ S from subset_union_left))
  unfold inc at h ⊢
  rw [Radial.absorb A hle] at h
  exact le_trans (sub_le_sub h2 le_rfl) h

def J (S : Finset X) (x : X) :=
  sInf ((fun t : ℝ => inc A (S.image (T.scale t)) x) '' Set.Ioi 0)

theorem jnonneg (S : Finset X) (x : X) : 0 ≤ J A T S x := by
  unfold J
  refine le_csInf ⟨_,⟨1,(one_pos : (0:ℝ)<1),rfl⟩⟩ ?_
  rintro _ ⟨_,_,rfl⟩
  exact inc_nonneg A _ _

theorem below (S : Finset X) (x : X) {t : ℝ} (ht : 0 < t) :
    J A T S x ≤ inc A (S.image (T.scale t)) x :=
  csInf_le ⟨0,by rintro _ ⟨_,_,rfl⟩;exact inc_nonneg _ _ _⟩ ⟨t,ht,rfl⟩

theorem jle (S : Finset X) (x : X) :
    J A T S x ≤ inc A S x := by
  have h := below A T S x one_pos
  have e : T.scale 1 = id := funext (fun z => T.scale_one z)
  simpa only [e,image_id] using h

theorem reach_scale (hs : T.vertex ∈ S) {s t : ℝ} (hs0 : 0 < s) (hle : s ≤ t)
    (z : X) (h : z ∈ S.image (T.scale s)) : Reach (S.image (T.scale t)) z := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  have ht := hs0.trans_le hle
  exact Reach.scaled T (by simpa only [T.scale_vertex ht.le] using mem_image_of_mem (T.scale t) hs)
    (mem_image_of_mem _ hu) ht hs0 hle

theorem jlim (disc : Disciplined A) (hs : T.vertex ∈ S) (x : X) :
    Tendsto (fun t : ℝ => inc A (S.image (T.scale t)) x) atTop (𝓝 (J A T S x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with t ht using ha.trans_le (below A T _ _ ht)
  intro b hb
  obtain ⟨_,⟨s,hs',rfl⟩,h⟩ := exists_lt_of_csInf_lt
    (Set.Nonempty.image (fun t : ℝ => inc A (S.image (T.scale t)) x)
      Set.nonempty_Ioi) hb
  filter_upwards [eventually_ge_atTop s] with t ht
  have he : S.Nonempty := ⟨T.vertex,hs⟩
  exact (diminish A disc (he.image _) (reach_scale T hs hs' ht) x).trans_lt h

end BOne.Axis
