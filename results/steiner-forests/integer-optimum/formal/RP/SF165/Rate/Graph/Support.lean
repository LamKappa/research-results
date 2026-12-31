import RP.SF165.Rate.Graph.JoinSpace
import RP.SF165.Rate.Graph.Linear

/-! Every feasible point of the odd-cut system has an actual parity join
in its positive nonloop support. This also supplies the alternating direction
in the degree-two case, without a separate matching argument. -/
namespace R65.Rate.Graph.Ends
open R67 R67.Guard Finset
noncomputable section
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

def incidence (G : Ends V E) (i : E) := single (G.a i) - single (G.b i)

omit [Fintype V] [Fintype E] in
theorem inc_edge (G : Ends V E) (x : V) (i : E) :
    G.incidence i x = flag {x} (G.a i)-flag {x} (G.b i) := by
  simp [incidence,single,flag,eq_comm]

omit [Fintype V] in
theorem demand_node (G : Ends V E) (b : E → Bit) (x : V) :
    combine G.incidence b x = G.parity {x} b := by
  change (∑ i,b i • G.incidence i) x = _
  rw [G.parity_decompose,sum_apply]
  exact sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul,inc_edge,mul_comm]

variable {G : Ends V E} {b : E → Bit} {y : E → ℚ}

theorem support_span (hy : G.Feasible b y) :
    combine G.incidence b ∈ rows G.incidence (G.live y) := by
  by_contra hn
  obtain ⟨f,hf,hz⟩ := separate hn
  let S := univ.filter fun x => f (single x) ≠ 0
  have ht (x : V) : flag S x = f (single x) := by
    rcases bit_cases (f (single x)) with he|he <;> simp [S,flag,he]
  have odd : G.parity S b = 1 := by
    rw [G.parity_decompose,← hf]
    change _ = f (∑ i,b i • G.incidence i)
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [ht,ht,map_smul,incidence,map_sub,smul_eq_mul,mul_comm]
  have he : ∑ e ∈ G.cut S,y e = 0 := by
    apply sum_eq_zero
    intro i hi
    by_contra h
    have hl : i ∈ G.live y :=
      mem_filter.mpr ⟨mem_univ _,G.cut_sub hi,(hy.lo i).lt_of_ne (Ne.symm h)⟩
    have hh := hz _ (row_mem G.incidence hl)
    rw [incidence,map_sub,sub_eq_zero] at hh
    exact (G.mem_cut.mp hi) ((flag_eq S _ _).mp
      ((ht _).trans (hh.trans (ht _).symm)))
  linarith only [he,hy.odd S odd]

theorem join_supported (hy : G.Feasible b y) :
    ∃ c : E → Bit, G.Join b c ∧ ∀ i ∉ G.live y, c i = 0 := by
  obtain ⟨w,hw⟩ := mem_rows_iff.mp (support_span hy)
  let c := fun i => if i ∈ G.live y then w i else 0
  have he : combine G.incidence c = combine G.incidence b := by
    change (∑ i,c i • G.incidence i) = _
    simpa [c,ite_smul] using hw
  refine ⟨c,?_,fun i hi => by simp [c,hi]⟩
  intro S
  rw [parity_nodes,parity_nodes]
  exact sum_congr rfl fun x _ => by rw [← demand_node,← demand_node,he]

end
end R65.Rate.Graph.Ends
