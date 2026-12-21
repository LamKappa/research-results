import OAI.LinearAlgebra.MatrixExponent.Prices.Chord
import OAI.LinearAlgebra.MatrixExponent.Routing.GeometryComparison

/-! A diagonal price on finite sets of marks obtained from the same
ordinary spectral homomorphism on each finite list of sites. -/
noncomputable section
namespace Word3.Diagonal
open OAI.LinearAlgebra.MatrixExponent
open Spectral
open scoped Classical NNReal

variable {F X : Type} [Field F] [MetricSpace X]
variable (A : Prices.Atlas F X)
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def cost (U : Finset X) : ℝ :=
  if h : U.Nonempty then
    letI : Nonempty U := h.to_subtype
    A.price (fun x : U => (x:X)) 2
  else 0

theorem nonneg (U : Finset X) : 0 ≤ cost A U := by
  unfold cost
  split
  · rename_i h
    let _ : Nonempty U := h.to_subtype
    exact A.nonnegative _ _
  · exact le_rfl

theorem place_full {S T : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype T] [DecidableEq T] [Nonempty T] (x : T → X) (f : S → T) :
    A.price (x ∘ f) 2 =
      A.price x (Tensor.shared F (Finset.univ.image f) 2) := by
  rw [A.place, Function.comp_apply, ← Tensor.place_shared, Tensor.shared_all]
  norm_num

theorem diagonal (x : I → X) : cost A (Finset.univ.image x) = A.price x 2 := by
  let U := Finset.univ.image x
  have h : U.Nonempty := Finset.univ_nonempty.image x
  let _ : Nonempty U := h.to_subtype
  let g (i : I) : U := ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  have surj : Function.Surjective g := by
    intro u
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp u.2
    exact ⟨i, Subtype.ext hi⟩
  have calc₁ := place_full A (fun y : U => (y:X)) g
  rw [Finset.image_univ_of_surjective surj, Tensor.shared_all] at calc₁
  unfold cost
  rw [dite_eq_left h]
  exact calc₁.symm

theorem shared {U : Finset I} (hu : U.Nonempty) (x : I → X) :
    cost A (U.image x) = A.price x (Tensor.shared F U 2) := by
  let _ : Nonempty U := hu.to_subtype
  have e : (Finset.univ.image (fun i : U => (i:I))) = U := by ext; simp
  have q := diagonal A (x ∘ fun i : U => (i:I))
  rw [place_full, e, ← Finset.image_image, e] at q
  exact q

theorem pair (x y : X) : cost A {x,y} = dist x y := by
  let z : Fin 2 → X := ![x,y]
  have h := shared A (U := {0,1}) (by simp) z
  rw [Finset.image_insert, Finset.image_singleton] at h
  exact h.trans (A.wire z 0 1)

theorem ordinary {S : Type} [Fintype S] [DecidableEq S] [Nontrivial S]
    (x : S → X) :
    ∃ (d : ℝ) (f : Tensor F S →+* ℝ), 0 ≤ d ∧ Monotone f ∧
      A.price x = Tensor.values d f := by
  obtain ⟨_,d,hd,f,hf,h⟩ := A.valid x
  exact ⟨d,f,hd.1,hf,h⟩

theorem point_mono {S : Type} [Fintype S] [DecidableEq S] [Nontrivial S]
    (x : S → X) {U V : Tensor F S} (h : U ≤ V) : A.price x U ≤ A.price x V := by
  obtain ⟨d,f,hd,hf,eq⟩ := ordinary A x
  rw [eq]
  by_cases hu : U = 0
  · rw [hu]
    simpa [Tensor.values] using Tensor.values_nonneg hd hf V
  have hu' := zero_lt_one.trans_le (Tensor.value_one_le hf hu)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Real.log_le_log hu' (hf h)) (Real.log_nonneg (by norm_num))) hd

theorem mono (x : I → X) {U V : Tensor F I} (h : U ≤ V) : A.price x U ≤ A.price x V := by
  let _ := Prices.Atlas.sum_nontrivial I I
  let z := Sum.elim x x
  change A.price (z ∘ Sum.inl) U ≤ A.price (z ∘ Sum.inl) V
  rw [A.place]
  exact point_mono A z (Tensor.place_mono _ h)

theorem mono_cost {U V : Finset X} (h : U ⊆ V) : cost A U ≤ cost A V := by
  by_cases hs : U.Nonempty
  · have hv : V.Nonempty := hs.mono h
    let _ : Nonempty U := hs.to_subtype
    let _ : Nonempty V := hv.to_subtype
    let f : U → V := fun a => ⟨a.1,h a.2⟩
    let v : V → X := fun a => a.1
    unfold cost
    rw [dite_eq_left hs, dite_eq_left hv]
    change A.price (v ∘ f) 2 ≤ A.price v 2
    rw [place_full]
    apply mono
    have hh := Tensor.shared_subset F (Finset.subset_univ (Finset.univ.image f)) 2
    rw [Tensor.shared_all] at hh
    exact hh
  · have hz : cost A U = 0 := by simp [cost,hs]
    exact hz.le.trans (nonneg A V)

theorem mid {B C D : Finset X} (hn : D.Nonempty)
    (h : ∀ z ∈ D, ∃ x ∈ B, ∃ y ∈ C,
      dist x z = dist x y / 2 ∧ dist z y = dist x y / 2) :
    2*cost A D ≤ cost A B + cost A C := by
  let _ : Nonempty D := hn.to_subtype
  have hh (z : D) := h z z.2
  choose x hx y hy hd he using hh
  have p : Finset.univ.image x ⊆ B := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hx i
  have q : Finset.univ.image y ⊆ C := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hy i
  let z (i : D) : X := i.1
  have ch := A.chord (x := x) (y := y) (z := z) (t := 1/2)
    (by norm_num) (by norm_num)
    (fun i => by dsimp [z]; rw [hd]; ring)
    (fun i => by dsimp [z]; rw [he]; ring) 2
  rw [← diagonal, ← diagonal A x, ← diagonal A y] at ch
  have full : Finset.univ.image z = D := by ext; simp [z]
  rw [full] at ch
  linarith only [ch,mono_cost A p,mono_cost A q]

theorem contract {x y : I → X} {o : X} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h0 : ∀ i, dist o (y i) = r*dist o (x i))
    (h1 : ∀ i, dist (y i) (x i) = (1-r)*dist o (x i)) :
    A.price y 2 ≤ r * A.price x 2 := by
  have hc := A.chord (x := fun _ => o) (y := x) (z := y) hr hr' h0 h1 2
  rw [A.collapsed _ (fun _ _ => dist_self o), mul_zero, zero_add] at hc
  exact hc

end Word3.Diagonal
