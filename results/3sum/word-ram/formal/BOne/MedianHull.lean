import BOne.MedianExist
import Word3.GeomPrice

/-! The chosen minimizer can be inserted as one extra diagonal mark
at no cost. Metric projection is needed only onto a closed midpoint
sublevel set, without any finite-dimensional hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 8000
namespace BOne.Median
open OAI.HyperbolicObstruction Word3.Geom
open scoped Classical

variable {X : Type} [MetricSpace X]

theorem project [CompleteSpace X] (h : CATZero X) (C : Set X)
    (he : C.Nonempty) (hc : IsClosed C)
    (hm : ∀ x ∈ C, ∀ y ∈ C, h.mid x y ∈ C) (z : X) :
    ∃ p ∈ C, ∀ w ∈ C, dist p w ≤ dist z w := by
  let _ : Nonempty C := he.to_subtype
  let _ : CompleteSpace C := hc.completeSpace_coe
  let f (p : C) := dist z (p:X) ^ 2
  let M (x y : C) : C := ⟨h.mid x y,hm x x.2 y y.2⟩
  have hM (x y : C) : dist x (M x y) = dist x y / 2 := h.dist_left_mid _ _
  have hn (x y : C) : f (M x y) ≤ (f x+f y)/2 - dist x y^2/4 := h.mid_cn _ _ _
  obtain ⟨p,hp⟩ := strongly_convex_minimum M f
    (by unfold f;fun_prop) ⟨0,by rintro _ ⟨q,rfl⟩;exact sq_nonneg _⟩ hn
  refine ⟨p,p.2,fun w hw => ?_⟩
  have hd : dist z (p:X)^2 + dist (p:X) w^2 ≤ dist z w^2 :=
    strongly_convex_variance M hM f hn p hp ⟨w,hw⟩
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp ((le_add_of_nonneg_left (sq_nonneg _)).trans hd)

theorem transport (P : Price X) (S : Finset X) (x y : X) :
    P.cost (insert x S) - P.cost (insert y S) ≤ dist x y := by
  have hg := P.join (A:=insert y S) (B:={x,y}) (C:={y})
    (by simp) (by simp) (by simp)
  have hh : insert x S ⊆ insert y S ∪ ({x,y}:Finset X) := by
    rw [Finset.insert_subset_iff]
    exact ⟨by simp, (Finset.subset_insert _ _).trans Finset.subset_union_left⟩
  rw [P.pair, P.single] at hg
  linarith only [P.mono hh,hg]

theorem free [CompleteSpace X] (h : CATZero X) (P : Price X) (S : Finset X)
    (he : S.Nonempty) (x : X) :
    ∃ o, P.cost (insert o S) ≤ P.cost S ∧ ∀ y ∈ S, dist o y ≤ dist x y := by
  let C := {u | P.cost (insert u S) ≤ P.cost S}
  have inc (z : X) (hz : z ∈ S) : z ∈ C := by
    change P.cost (insert z S) ≤ _
    rw [Finset.insert_eq_of_mem hz]
  have lip : LipschitzWith 1 (fun z => P.cost (insert z S)) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_sub_le_iff]
    exact ⟨transport P S u v,(transport P S v u).trans_eq (dist_comm _ _)⟩
  have closed : IsClosed C := isClosed_le lip.continuous continuous_const
  have mid (u : X) (hu : u ∈ C) (v : X) (hv : v ∈ C) : h.mid u v ∈ C := by
    have hh := P.mid (A:=insert u S) (B:=insert v S)
      (C:=insert (h.mid u v) S) (Finset.insert_nonempty _ _) (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact ⟨u,by simp,v,by simp,h.dist_left_mid u v,h.dist_mid_right u v⟩
        exact ⟨z,by simp [hz],z,by simp [hz],by simp,by simp⟩)
    simp only [C, Set.mem_ofPred_eq] at hu hv ⊢
    linarith only [hu,hv,hh]
  obtain ⟨z,hz⟩ := he
  obtain ⟨o,ho,le⟩ := project h C ⟨z,inc z hz⟩ closed mid x
  exact ⟨o,ho,fun y hy => le y (inc y hy)⟩

theorem marked [CompleteSpace X] (h : CATZero X) (P : Price X) (v : Fin 3 → X)
    {a b : ℝ} (hb : 0 < b) (hle : b ≤ a) :
    ∃ o, P.cost {o,v 0,v 1,v 2} ≤ P.cost {v 0,v 1,v 2} ∧
      ∀ w, load a b v o ≤ load a b v w := by
  obtain ⟨x,hx⟩ := exists_min h v hb hle
  obtain ⟨o,ho,hd⟩ := free h P {v 0,v 1,v 2} (by simp) x
  exact ⟨o,ho,fun w => le_trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hd (v 0) (by simp)) (hb.le.trans hle))
      (mul_le_mul_of_nonneg_left (hd (v 1) (by simp)) hb.le))
      (mul_le_mul_of_nonneg_left (hd (v 2) (by simp)) hb.le)) (hx w)⟩

end BOne.Median
