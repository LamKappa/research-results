import BOne.CellObjective

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c : ℝ}

variable (p : Sample K) {δ ε : ℝ}

theorem Sample.profitable (fl : Flat K) (hε : 0 ≤ ε) (h : δ * p.size < p.value ε) :
    p.good := by
  rcases p.nonneg.eq_or_lt with he|he
  · exfalso
    have hh := h.trans_le (p.bounded fl hε)
    rw [←he,mul_zero] at hh
    exact lt_irrefl _ hh
  exact he

theorem Sample.value_zero : p.value 0=p.raw := by simp [value,net,raw]

theorem Sample.value_cont : Continuous (fun ε => p.value ε) := by
  unfold value net fee rate
  fun_prop

theorem Sample.persist (fl : Flat K) (h : 0 < p.raw) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, (values K ε).Nonempty ∧ δ < peak K ε := by
  have hp := p.profitable fl le_rfl (δ:=0) (by rw [zero_mul,p.value_zero];exact h)
  have h0 : 0 < p.amount 0 := div_pos (p.value_zero.symm ▸ h) hp
  obtain ⟨δ,hδ,hd⟩ := exists_between h0
  have ht : Continuous (fun ε => p.amount ε) := p.value_cont.div_const _
  refine ⟨δ,hδ,?_⟩
  filter_upwards [(ht.continuousAt (x:=0)).continuousWithinAt.eventually
    (lt_mem_nhds hd),self_mem_nhdsWithin] with ε h hε
  exact ⟨⟨_,p,hp,rfl⟩,lt_of_lt_of_le h (p.le_peak fl (le_of_lt hε) hp)⟩

theorem positive (fl : Flat K) (h : ¬ Weak K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, (values K ε).Nonempty ∧ δ < peak K ε := by
  unfold Weak at h
  push Not at h
  obtain ⟨X,E,met,cm,g,ip,fd,ms,bs,M,H,N,e,he,x,y,z,i,j,k,r,s,t,d,h⟩ := h
  exact Sample.persist (K:=K)
    { X:=X,E:=E,M:=M,H:=H,N:=N,e:=e,he:=he,x:=x,y:=y,z:=z,i:=i,j:=j,k:=k,
      r:=r,s:=s,t:=t,d:=d } fl h

theorem Sample.split (n : p.E) (hn : n ≠ 0) (ε : ℝ) :
    (p.part (insert n p.N)).value ε + (p.part (insert (-n) p.N)).value ε =
      p.value ε :=
  split_net _ _ _ _ _ _ _ _ _ hn

theorem Sample.split_size (n : p.E) (hn : n ≠ 0) :
    (p.part (insert n p.N)).size + (p.part (insert (-n) p.N)).size = p.size :=
  split_mass _ _ hn

theorem Sample.keep_side (h : δ * p.size < p.value ε) (n : p.E) (hn : n ≠ 0) :
    ∃ N : Finset p.E, p.N ⊆ N ∧ (n ∈ N ∨ -n ∈ N) ∧
      δ * (p.part N).size < (p.part N).value ε := by
  rw [←p.split n hn,←p.split_size n hn,mul_add] at h
  rcases lt_or_ge (δ*(p.part (insert n p.N)).size) ((p.part (insert n p.N)).value ε) with h'|h'
  · exact ⟨_,subset_insert ..,Or.inl (mem_insert_self ..),h'⟩
  exact ⟨_,subset_insert ..,Or.inr (mem_insert_self ..),by linarith only [h,h']⟩

end BOne.Cell
