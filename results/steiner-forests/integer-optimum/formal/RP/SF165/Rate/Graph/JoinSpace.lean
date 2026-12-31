import RP.SF165.Rate.Graph.Pivot
import RP.SF165.Rate.Graph.Odd

namespace R65.Rate.Graph.Ends
open R67 Finset
noncomputable section
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype E]

abbrev Face (V E : Type) := E ⊕ E ⊕ Finset V
def linearRow (S : Finset E) : (E → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ e ∈ S, x e
  map_add' x y := by simp [sum_add_distrib]
  map_smul' t x := by simp [mul_sum]

def joinSystem (G : Ends V E) (b : E → Bit) : Poly (Face V E) E where
  lin
    | .inl e => LinearMap.proj e
    | .inr (.inl e) => -LinearMap.proj e
    | .inr (.inr S) => linearRow (G.cut S)
  rhs
    | .inl _ => 0
    | .inr (.inl _) => -1
    | .inr (.inr S) => if G.parity S b = 1 then 1 else -1

variable {G : Ends V E} {b : E → Bit} {y : E → ℚ}
theorem system_good : (G.joinSystem b).Good y ↔ G.Feasible b y := by
  constructor
  · intro h
    refine ⟨fun e => h (.inl e),?_,?_⟩
    · intro e
      exact neg_le_neg_iff.mp (h (.inr (.inl e)))
    intro S he
    have h₁ : (if G.parity S b = 1 then (1:ℚ) else -1) ≤ ∑ i ∈ G.cut S,y i :=
      h (.inr (.inr S))
    rwa [ite_eq_left he] at h₁
  intro h i
  rcases i with e|e|S
  · exact h.lo _
  · exact neg_le_neg (h.hi _)
  change (if G.parity S b = 1 then (1:ℚ) else -1) ≤ ∑ i ∈ G.cut S,y i
  split
  next he => exact h.odd S he
  exact (show (-1:ℚ) ≤ 0 by norm_num).trans (sum_nonneg fun i _ => h.lo i)

theorem system_bounded (G : Ends V E) (b : E → Bit) : (G.joinSystem b).Bounded := by
  intro d hd
  obtain ⟨e,he⟩ := Function.ne_iff.mp hd
  rcases lt_or_gt_of_ne (show d e ≠ 0 from he) with h|h
  · exact ⟨.inl e,h⟩
  exact ⟨.inr (.inl e),neg_neg_of_pos h⟩

def live (G : Ends V E) (y : E → ℚ) : Finset E :=
  univ.filter (fun i => G.a i ≠ G.b i ∧ 0 < y i)

def busy (G : Ends V E) (b : E → Bit) (y : E → ℚ) : Finset V :=
  G.verts.filter fun x => G.parity {x} b = 1 ∧ (∑ e ∈ G.cut {x}, y e) = 1

def Lone (G : Ends V E) (b : E → Bit) (y : E → ℚ) :=
  ∀ S, G.parity S b = 1 → (∑ e ∈ G.cut S, y e) = 1 →
    ∃ v ∈ G.busy b y, G.cut S = G.cut {v}

def Fractional (G : Ends V E) (y : E → ℚ) := ∀ i, G.a i ≠ G.b i → y i < 1

theorem rigid_zero (hx : G.Feasible b y) (hl : G.Lone b y) (hf : G.Fractional y)
    (hr : (G.joinSystem b).Rigid y) {d : E → ℚ}
    (hd : ∀ e ∉ G.live y, d e = 0) (hz : ∀ v ∈ G.busy b y, ∑ e ∈ G.cut {v}, d e = 0) :
    d = 0 := by
  apply hr
  rintro (e|e|S) h
  · apply hd
    have he : 0 = y e := h
    simp [live,← he]
  · have he : -(1:ℚ) = -y e := h
    have ht : G.a e = G.b e := by
      by_contra hn
      linarith only [hf e hn,he]
    change -(d e) = 0
    rw [hd e (by simp [live,ht]),neg_zero]
  change (if G.parity S b = 1 then (1:ℚ) else -1) = ∑ i ∈ G.cut S,y i at h
  change ∑ i ∈ G.cut S,d i = 0
  split at h
  next he =>
    obtain ⟨v,hv,h₁⟩ := hl _ he h.symm
    rw [h₁]
    exact hz v hv
  have h₁ := sum_nonneg (s:=G.cut S) (fun e _ => hx.lo e)
  linarith only [h₁,h]

end
end R65.Rate.Graph.Ends
