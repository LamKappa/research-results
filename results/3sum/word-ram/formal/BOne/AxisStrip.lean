import BOne.AxisPrice
import BOne.AxisContract
import Word3.GeomPrice

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Horizontal extrusion adds the translation length exactly. -/
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} (h : CATZero X)
    (A : Prices.Atlas K X) {S : Finset X} {x : X}

theorem convex_cost {S U V : Finset X} (hv : V.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (H : ∀ z ∈ V, ∃ x ∈ S, ∃ y ∈ U, dist x z=t*dist x y ∧ dist z y=(1-t)*dist x y) :
    Diagonal.cost A V ≤ (1-t)*Diagonal.cost A S+t*Diagonal.cost A U := by
  let _ : Nonempty V := hv.to_subtype
  choose a ha b hb c d using fun i : V => H i i.2
  let w := fun i : V => (i:X)
  have h₁ : univ.image a ⊆ S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact ha i
  have h₂ : univ.image b ⊆ U := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hb i
  have hc := A.chord (x:=a) (y:=b) (z:=w) ht hu c d 2
  rw [←Diagonal.diagonal,←Diagonal.diagonal A a,←Diagonal.diagonal A b,
    show univ.image w=V by ext;simp [w]] at hc
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left (Diagonal.mono_cost A h₁)
    (sub_nonneg.mpr hu)) (mul_le_mul_of_nonneg_left (Diagonal.mono_cost A h₂) ht))

theorem bridge (P : Geom.Price X) (x y : X) {U : Finset X}
    (hx : x ∈ S) (hy : y ∈ U) :
    P.cost (S ∪ U) ≤ P.cost S+P.cost U+dist x y := by
  have ha := P.join (A:=S) (B:={x,y}) (C:={x}) (by simp) (by simp [hx]) (by simp)
  have hb := P.join (A:=S ∪ {x,y}) (B:=U) (C:={y}) (by simp) (by simp) (by simp [hy])
  rw [P.pair, P.single] at ha
  rw [P.single] at hb
  have hm : S ∪ U ⊆ S ∪ {x,y} ∪ U := union_subset_union subset_union_left (Subset.refl _)
  linarith only [P.mono hm,ha,hb]

theorem Horizontal.strip_upper (hx : Horizontal T x) (disc : Disciplined A) (hs : S.Nonempty) :
    Diagonal.cost A (S ∪ S.image (T.add h x)) ≤ Diagonal.cost A S + dist T.vertex x := by
  obtain ⟨P,hP⟩ := disc
  obtain ⟨z,hz⟩ := hs
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (ht.mul_const (Diagonal.cost A S)).const_add (Diagonal.cost A S + dist T.vertex x)
  rw [zero_mul,add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht hu
  have ht : 0 < t := ht
  have hu : t ≤ 1 := le_of_lt hu
  let v := T.scale t⁻¹ x
  have hv := hx.mul (inv_nonneg.mpr ht.le)
  have hb := bridge P z (T.add h v z) hz (mem_image_of_mem (T.add h v) hz)
  rw [hP,tr A h hv,hv.join h,length T (inv_nonneg.mpr ht.le)] at hb
  have H := convex_cost A (S:=S) (U:=S ∪ S.image (T.add h v))
    (V:=S ∪ S.image (T.add h x)) ((show S.Nonempty from ⟨z,hz⟩).mono subset_union_left)
    ht.le hu (by
      intro a ha
      rcases mem_union.mp ha with hl|hr
      · exact ⟨a,hl,a,mem_union_left _ hl,by simp,by simp⟩
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
      exact ⟨b,hb,T.add h v b,mem_union_right _ (mem_image_of_mem _ hb),hx.translate_chord h b ht hu⟩)
  have hh := mul_le_mul_of_nonneg_left hb ht.le
  linarith only [H,hh,congrArg (fun r => r*dist T.vertex x) (mul_inv_cancel₀ ht.ne')]

theorem Horizontal.strip_lower (hx : Horizontal T x) (disc : Disciplined A) (hs : S.Nonempty) :
    Diagonal.cost A S+dist T.vertex x ≤ Diagonal.cost A (S ∪ S.image (T.add h x)) := by
  let a (n : ℕ) := T.scale n x
  have ha (n) : Horizontal T (a n) := hx.mul (by positivity)
  let V (n) := S.image (T.add h (a n))
  obtain ⟨z,hz⟩ := hs
  have hv (n) : Diagonal.cost A (V n) = Diagonal.cost A S := tr A h (ha n) S
  have hstep (n) : V n ∪ V (n+1) = (S ∪ S.image (T.add h x)).image (T.add h (a n)) := by
    rw [image_union,image_image]
    have he : T.add h (a n) x = a (n+1) := by
      apply Axis.ext T
      intro w
      rw [(ha n).dot h]
      unfold a
      rw [T.pairing_scale_left (by positivity),T.pairing_scale_left (by positivity),Nat.cast_succ]
      ring
    have e : T.add h (a n) ∘ T.add h x = T.add h (a (n+1)) := by
      funext w
      rw [Function.comp_apply,(ha n).assoc h hx,he]
    rw [e]
  have hd (n : ℕ) :
      2*dist (T.add h (a 0) z) (T.add h (a n) z) = n*(2*dist T.vertex x) := by
    rw [(ha 0).moves h (ha n)]
    unfold a
    rw [Nat.cast_zero,T.scale_zero,length T (by positivity)]
    ring
  obtain ⟨P,hP⟩ := disc
  have q := P.strip V (fun n => T.add h (a n) z) (fun n => mem_image_of_mem _ hz)
    (m:=2*Diagonal.cost A S) (b:=2*Diagonal.cost A (S ∪ S.image (T.add h x)))
    (fun n => by rw [hP,hv]) (fun n => by rw [hP,hstep,tr A h (ha n)]) hd
  linarith only [q]

end BOne.Axis
