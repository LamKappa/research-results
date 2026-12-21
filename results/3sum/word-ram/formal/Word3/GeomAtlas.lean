import Word3.Atlas
import Word3.GeomBridge

/-!
Transfer the original diagonal price to both tangent cones used in the chord
inequality. All sets of placements and all tensors on them use one common
limit atlas. The input laws are the finite diagonal inequalities only.
-/
noncomputable section
namespace Word3.Geom

open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent
open UniformSpace Filter Topology
open scoped Classical

variable {F X : Type} [Field F] [MetricSpace X]

theorem comparison_cat [CompleteSpace X] (C : Routing.Comparison X) : CATZero X := by
  let u : Routing.Fraction := ⟨1/2, by norm_num⟩
  apply catZero_of_midpoints (C.seg u)
  · intro x y
    have hh := (C.along u x y).start
    change _ = 1/2 * dist x y at hh
    rw [hh]
    ring
  · intro x y z
    have hh := C.along u x y z
    rw [dist_comm _ z,dist_comm x z,dist_comm y z] at hh
    dsimp only [u] at hh
    linarith only [hh]

/-- Simultaneous nonincrease for all placed diagonal labels. -/
theorem tangent_atlas (A : Prices.Atlas F X) (h : CATZero X) (o : X) :
    ∃ B : Prices.Atlas F (TangentCone h o),
      ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → X),
        B.price (TangentCone.log h o ∘ v) 2 ≤ A.price v 2 := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  let w (n : ℕ) := TangentCone.atScale h o (TangentCone.shrink n)
  let s (n : ℕ) := (TangentCone.shrink n)⁻¹
  have hs (n : ℕ) : 0 ≤ s n := inv_nonneg.mpr (TangentCone.shrink_pos n).le
  have hd (a b : TangentRay h o) :
      Tendsto (fun n => s n * dist (w n a) (w n b)) (l : Filter ℕ) (𝓝 (dist a b)) := by
    have hh := TangentCone.approxDist_tendsto h o a b
    unfold TangentCone.approxDist at hh
    simpa only [div_eq_inv_mul] using hh.mono_left (Ultrafilter.of_le _)
  obtain ⟨R,hR⟩ := Prices.Atlas.scaled_limit l (fun _ => X) (fun _ => A) w s hs hd
  obtain ⟨B,hB⟩ := R.dense (fun x => (x : TangentCone h o))
    (Isometry.of_dist_eq Completion.dist_eq) Completion.denseRange_coe
  refine ⟨B, ?_⟩
  intro S _ _ _ v
  let v' := TangentRay.log h o ∘ v
  change B.price ((fun r : TangentRay h o => (r : TangentCone h o)) ∘ v') 2 ≤ _
  rw [hB S v']
  apply le_of_tendsto (hR v' 2)
  apply Eventually.of_forall
  intro n
  have hn := TangentCone.shrink_pos n
  have hn' : TangentCone.shrink n ≤ 1 := by
    unfold TangentCone.shrink
    apply (div_le_one (by positivity)).mpr
    simp
  have hc := Diagonal.contract A (x:=v) (y:= fun i => w n (v' i)) (o:=o) hn.le hn'
    (fun i => by
      simpa only [w,v',Function.comp_apply,TangentRay.log,TangentCone.atScale,
        NNReal.coe_one,mul_one] using h.segment_left o (v i) ⟨hn.le,hn'⟩)
    (fun i => by
      simpa only [w,v',Function.comp_apply,TangentRay.log,TangentCone.atScale,
        NNReal.coe_one,mul_one] using h.segment_right o (v i) ⟨hn.le,hn'⟩)
  exact (inv_mul_le_iff₀ hn).mpr hc

theorem cost_triple (A : Prices.Atlas F X) (v : Fin 3 → X) :
    Diagonal.cost A {v 0,v 1,v 2} = A.price v 2 := by
  have hd := Diagonal.diagonal A v
  rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide,
      Finset.image_insert,Finset.image_insert,Finset.image_singleton] at hd
  exact hd

/-- Only the two finite diagonal inequalities, uniformly on all metric
spaces. No assumption about a cost on an infinite placement is required. -/
def AdmitsPrices (F : Type) [Field F] : Prop :=
  ∀ {Y : Type} [MetricSpace Y] (A : Prices.Atlas F Y), ∃ P : Price Y, P.cost = Diagonal.cost A

theorem admits_of_diagonal
    (htriangle : ∀ {Y : Type} [MetricSpace Y] (A : Prices.Atlas F Y) (x y z : Y),
      2 * Diagonal.cost A {x,y,z} ≤ dist x y + dist y z + dist z x)
    (hsub : ∀ {Y : Type} [MetricSpace Y] (A : Prices.Atlas F Y) (U V : Finset Y),
      (U ∩ V).Nonempty →
      Diagonal.cost A (U ∪ V) + Diagonal.cost A (U ∩ V) ≤ Diagonal.cost A U + Diagonal.cost A V) :
    AdmitsPrices F := by
  intro Y _ A
  have hjoin {U V W : Finset Y} (hne : W.Nonempty) (hu : W ⊆ U) (hv : W ⊆ V) :
      Diagonal.cost A (U ∪ V) + Diagonal.cost A W ≤ Diagonal.cost A U + Diagonal.cost A V := by
    have hi := Finset.subset_inter hu hv
    exact (add_le_add le_rfl (Diagonal.mono_cost A hi)).trans (hsub A U V (hne.mono hi))
  exact ⟨⟨Diagonal.cost A,Diagonal.mono_cost A,Diagonal.pair A,htriangle A,hjoin,
    Diagonal.mid A⟩,rfl⟩

theorem double_budget (hp : AdmitsPrices F) (A : Prices.Atlas F X) (h : CATZero X)
    (v : Fin 3 → X) (hv : A.price v 2 ≤ 1) : DoubleBudget h (v 0) (v 1) (v 2) := by
  intro o q
  obtain ⟨B,hB⟩ := tangent_atlas A h o
  obtain ⟨D,hD⟩ := tangent_atlas B (tangentCAT h o) q
  obtain ⟨P,hP⟩ := hp D
  refine ⟨P,?_⟩
  rw [hP]
  let v' := TangentCone.log h o ∘ v
  let v'' := TangentCone.log (tangentCAT h o) q ∘ v'
  exact (cost_triple D v'').le.trans ((hD v').trans ((hB v).trans hv))

theorem atlas_geometry [CompleteSpace X] (hp : AdmitsPrices F)
    (A : Prices.Atlas F X) (C : Routing.Comparison X) (v : Fin 3 → X) (hv : A.price v 2 ≤ 1)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a+b+c=1) :
    ∃ o : X, dist o (v 0) ≤ 1 ∧ dist o (v 1) ≤ 1 ∧ dist o (v 2) ≤ 1 ∧
      GeometryData a b c (dist o (v 0)) (dist o (v 1)) (dist o (v 2))
        (dist (v 1) (v 2)) (dist (v 2) (v 0)) (dist (v 0) (v 1)) := by
  have h := comparison_cat C
  have hh := (cost_triple A v).le.trans hv
  apply geometry_data h _ _ _ ha hb hc hs (double_budget hp A h v hv)
  all_goals
    rw [← Diagonal.pair A]
    exact (Diagonal.mono_cost A (by simp [Finset.insert_subset_iff])).trans hh

end Word3.Geom
