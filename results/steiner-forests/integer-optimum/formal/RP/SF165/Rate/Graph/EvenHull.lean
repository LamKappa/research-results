import RP.SF165.Rate.Graph.Join
import RP.SF165.Rate.Graph.Marginals

/-! The parity-cut inequalities suffice for a finite common distribution.
For each orthant flip, use a dominated join, and interpolate the resulting
laws one coordinate at a time. This includes loops and repeated edges. -/
namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Ends V E} {x : E → ℚ}

def flip (b : E → Bit) (x : E → ℚ) (i : E) := if b i = 0 then x i else 1-x i
def InHull (G : Ends V E) (x : E → ℚ) := ∀ b, G.Feasible b (flip b x)

theorem even_law (h : InHull G x) :
    ∃ p : Law (E → Bit), p.Supports G.Even ∧ ∀ i,p.avg (fun c => oneBit (c i)) = x i := by
  refine orthants (X:=E → Bit) (I:=E) (P:=G.Even) (x:=fun c i => oneBit (c i)) (y:=x) ?_
  intro b
  obtain ⟨d,hd,hx⟩ := G.joins b _ (h b)
  refine ⟨d.map (fun c => c+b),fun j hj => (G.join_iff ..).mp (hd j hj),?_⟩
  intro i
  rw [Law.map_avg]
  specialize hx i
  rcases bit_cases (b i) with he|he
  · simpa [toward,flip,he] using hx
  have ht : d.avg (fun c => oneBit (c i) + oneBit (c i+1)) = 1 := by
    simp only [bit_unit,Law.const]
  rw [Law.add] at ht
  simp only [toward,he,one_ne_zero,ite_false,Pi.add_apply]
  simp only [flip,he,one_ne_zero,ite_false] at hx
  linarith only [hx,ht]

theorem oneBit_bounds (b : Bit) : 0 ≤ oneBit b ∧ oneBit b ≤ 1 := by
  unfold oneBit; split <;> norm_num

theorem pinned {X : Type} {p : Law X} {f : X → Bit}
    {b : Bit} (h : p.avg (fun c => oneBit (f c)) = oneBit b) :
    p.Supports (fun c => f c = b) := by
  rcases bit_cases b with rfl|rfl
  · have hn : p.avg (fun c => 1 + oneBit (f c)) ≤ 1 := by
      rw [Law.add,Law.const,h]
      norm_num [oneBit]
    have he := p.pins (fun c => 1 + oneBit (f c))
      (fun i _ => le_add_of_nonneg_right (oneBit_bounds (f (p.out i))).1) hn
    intro i hi
    have h₁ := he i hi
    by_contra h'
    simp [oneBit,h'] at h₁
  have hn : p.avg (fun c => 2-oneBit (f c)) ≤ 1 := by
    rw [Law.sub,Law.const,h]
    norm_num [oneBit]
  have he := p.pins (fun c => 2-oneBit (f c)) (fun i _ => by
    dsimp only
    linarith only [(oneBit_bounds (f (p.out i))).2]) hn
  intro i hi
  have h₁ := he i hi
  exact (bit_cases _).resolve_left fun h' => by norm_num [h',oneBit] at h₁

omit [Fintype V] in
theorem hull_of {x : E → ℚ} (h : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (test : ∀ b S, G.parity S b = 1 → 1 ≤ ∑ i ∈ G.cut S,flip b x i) :
    InHull G x := by
  intro b
  refine ⟨?_,?_,test b⟩ <;> intro i <;> unfold flip <;> split <;> linarith only [h i]

end
end R65.Rate.Graph
