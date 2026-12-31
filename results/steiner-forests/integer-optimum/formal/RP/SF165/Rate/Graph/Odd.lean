import RP.SF165.Rate.Graph.Base
import RP.SF165.Rate.Graph.Law

/-! An odd set is specified by a boundary edge vector b: the desired join
has exactly the same parity as b on each cut, including cuts of singletons. -/
namespace R65.Rate.Graph
open Finset R67
noncomputable section
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E]
namespace Ends

def parity (G : Ends V E) (S : Finset V) (b : E → Bit) := ∑ i ∈ G.cut S, b i
def Join (G : Ends V E) (b c : E → Bit) := ∀ S, G.parity S c = G.parity S b
def Even (G : Ends V E) (b : E → Bit) := ∀ S, G.parity S b = 0

structure Feasible (G : Ends V E) (b : E → Bit) (y : E → ℚ) : Prop where
  lo : ∀ e, 0 ≤ y e
  hi : ∀ e, y e ≤ 1
  odd : ∀ S, G.parity S b = 1 → 1 ≤ ∑ e ∈ G.cut S, y e

def Dominated (G : Ends V E) (b : E → Bit) (y : E → ℚ) :=
  ∃ d : Law (E → Bit), d.Supports (G.Join b) ∧
    ∀ e, d.avg (fun c => oneBit (c e)) ≤ y e

theorem dominated_mix {G : Ends V E} {b : E → Bit} {x y : E → ℚ} {t : ℚ}
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : G.Dominated b x) (hy : G.Dominated b y) :
    G.Dominated b (t • x+(1-t) • y) := by
  obtain ⟨d,h₀,h₁⟩ := hx
  obtain ⟨e,h₂,h₃⟩ := hy
  refine ⟨d.mix e t ht hu,d.mix_support e t ht hu h₀ h₂,?_⟩
  intro i
  rw [Law.mix_avg]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ i) ht)
    (mul_le_mul_of_nonneg_left (h₃ i) (sub_nonneg.mpr hu))

omit [Fintype E] in
theorem odd_at_least {S : Finset E} {b : E → Bit} (h : ∑ i ∈ S, b i = 1) :
    1 ≤ ∑ i ∈ S, oneBit (b i) := by
  obtain ⟨i,hi,he⟩ : ∃ i ∈ S, b i ≠ 0 := by
    by_contra! hn
    rw [sum_eq_zero hn] at h
    exact zero_ne_one h
  rw [← add_sum_erase _ _ hi,oneBit,ite_eq_right he]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun j _ => by unfold oneBit; split <;> norm_num

theorem parity_add (G : Ends V E) (S : Finset V) (b c : E → Bit) :
    G.parity S (b+c) = G.parity S b + G.parity S c := by
  simp only [parity,Pi.add_apply,sum_add_distrib]

theorem join_iff (G : Ends V E) (b c : E → Bit) :
    G.Join b c ↔ G.Even (c+b) := by
  simp only [Join,Even,parity_add,opposite]

theorem parity_decompose (G : Ends V E) (S : Finset V) (b : E → Bit) :
    G.parity S b =
    ∑ i, (flag S (G.a i)-flag S (G.b i))*b i := by
  unfold parity
  rw [cut,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases a : G.a i ∈ S <;> by_cases e : G.b i ∈ S <;>
    simp [flag,a,e,binary_neg]

theorem parity_nodes (G : Ends V E) (S : Finset V) (b : E → Bit) :
    G.parity S b = ∑ x ∈ S, G.parity {x} b := by
  simp only [parity_decompose]
  rw [sum_comm (s:=S)]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, sum_sub_distrib]
  simp [flag]

theorem cut_sub {G : Ends V E} {S : Finset V} {e : E} (h : e ∈ G.cut S) :
    G.a e ≠ G.b e := by
  intro he
  exact (G.mem_cut.mp h) (by rw [he])

end Ends
end
end R65.Rate.Graph
