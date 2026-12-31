import BOne.CellContact

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Two successive scalar limits, one at fixed penalty and one
with vanishing penalties. All comparison hypotheses here quantify
only over real sequences. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] {δ ρ C η ε : ℝ}

structure Family (δ ρ C : ℝ) where
  p : ℕ → Profile
  ε : ℕ → ℝ
  v : Profile
  contact : ∀ n, Contact (p n) δ ρ C (ε n)
  limit : Follows p v
  valid : Valid v δ ρ
  zero : Approaches ε 0

def Family.cycle (Q : Family δ ρ C) : Family δ ρ C :=
  ⟨fun n => (Q.p n).cycle,Q.ε,Q.v.cycle,fun n => (Q.contact n).cycle,
    Q.limit.cycle,Q.valid.cycle,Q.zero⟩

def Exclusion := ∀ (δ ρ C : ℝ), Family δ ρ C → False

theorem choose_contact [Infinite K] (fl : Flat K) (L : Transform)
    (pr : Geom.AdmitsPrices K) (hd : 0 < δ)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, (values K ε).Nonempty ∧ δ < peak K ε) :
    ∃ ρ C : ℝ, Nonempty (Family δ ρ C) := by
  obtain ⟨ρ,C,m⟩ := uniform_margin hd
  have hm (n : ℕ) : ∃ (ε : ℝ) (v : Profile), ε ≤ speed n ∧ Contact v δ ρ C ε := by
    have e := h.and (Eventually.and self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (speed_pos n))))
    obtain ⟨ε,⟨u,hu⟩,he,hε⟩ := e.exists
    obtain ⟨D⟩ := select_series fl L m he u hu
    obtain ⟨v,hv⟩ := D.contact pr
    exact ⟨ε,v,le_of_lt hε,hv⟩
  choose ε p he hp using hm
  obtain ⟨v,hv,hp'⟩ := choose_profile (p:=p) (fun n => (hp n).toValid)
  have l : Approaches ε 0 := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds speed_lim (fun n => (hp n).he.le) he
  exact ⟨ρ,C,⟨p,ε,v,hp,hp',hv,l⟩⟩

theorem Exclusion.small [Infinite K] (q : Exclusion)
    (fl : Flat K) (L : Transform) (pr : Geom.AdmitsPrices K) : Small K := by
  intro δ hd h
  obtain ⟨ρ,C,⟨D⟩⟩ := choose_contact fl L pr hd h
  exact q δ ρ C D

end BOne.Cell
