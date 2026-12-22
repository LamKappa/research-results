import RP.Exchange.Coarsen

namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {m d b n s : ℕ} {ε : ℝ}
def factor (m d : ℕ) := 1 + d*scale d m*(4*d+1)

structure Family (ε : ℝ) (m s : ℕ) (g : Diagram d b n) : Prop where
  small : 3 < ε*m
  weight : 4 ≤ m
  degree : d = 10*m
  length : n+2 = 2*d
  width : b = scale d m * s
  size : 0 < s
  exp : Expands g.π m s

namespace Family
variable {g : Diagram d b n} (w : Family ε m s g)
include w
theorem large : 2 ≤ d := by have := w.weight;have := w.degree;omega
theorem large_b : s ≤ b := by
  have hs := scale_pos (m:=m) (show 0 < d by have := w.large;omega)
  exact w.width.symm ▸ Nat.le_mul_of_pos_left _ hs
theorem vertices :
    s ≤ Fintype.card (Vertex d b n) ∧ Fintype.card (Vertex d b n) ≤ factor m d * s := by
  rw [vertex_size w.length]
  have hd : 0 < d := by have := w.large;omega
  have hb := w.large_b
  constructor
  · exact hb.trans ((Nat.le_mul_of_pos_left _ hd).trans
      ((Nat.le_mul_of_pos_right _ (show 0 < 4*d+1 by omega)).trans (Nat.le_add_left _ _)))
  rw [w.width,factor]
  calc
    _ ≤ s+d*(scale d m*s)*(4*d+1) := Nat.add_le_add_right w.size _
    _ = _ := by ring

theorem high {D : Needs d b n} (hD : Admissible g D) {P} (hp : g.minimum m D P) :
    (2-ε)*(bill m P:ℝ) < (fee m (∅ : Finset (Old d b n)) ∅:ℝ) := by
  let i : Rail d := ⟨0,by have := w.large; omega⟩
  have hc : bill m P ≤ fee m (omitArms i) (univ : Finset (Leaf d b n)) :=
    hp.2 _ (g.extended hD i)
  rw [rail_cost m w.weight] at hc
  rw [price_T m w.weight]
  exact ratio_real m w.weight w.small w.degree w.length (w.size.trans_le w.large_b) hc

theorem pointwise {D : Needs d b n} (hD : Admissible g D) (R : Finset (Old d b n))
    (A : Finset (Leaf d b n)) (hf : g.graph.Feasible (kept R A) D) (hs : (g.hubs A).card ≤ s) :
    4*fee m (∅ : Finset (Old d b n)) ∅ + A.card ≤ 4*fee m R A := by
  rw [price_T m w.weight]
  exact g.local_bound m R A w.weight w.degree w.exp (g.original hD hf) hs

theorem strict {D : Needs d b n} (hD : Admissible g D) (R : Finset (Old d b n))
    (A : Finset (Leaf d b n)) (hf : g.graph.Feasible (kept R A) D)
    (hc : fee m R A < fee m (∅ : Finset (Old d b n)) ∅) :
    s < (g.hubs A).card ∧ Fintype.card (Vertex d b n) < factor m d * (g.hubs A).card := by
  have hh : s < (g.hubs A).card := by
    by_contra! hx
    have := w.pointwise hD R A hf hx
    omega
  exact ⟨hh,w.vertices.2.trans_lt (Nat.mul_lt_mul_of_pos_left hh (by unfold factor;omega))⟩

end Family

/-- First passage works for arbitrary finite traces and unbounded deletions. -/
theorem crossing {s k : ℕ} (f : ℕ → ℕ) (hs : 0 < s)
    (h₀ : f 0 = 0) (hL : s < f k)
    (hm : ∀ i < k, 4*f (i+1) ≤ 4*f i + s) :
    ∃ i ≤ k, s ≤ 2*f i ∧ f i ≤ s := by
  have ex : ∃ i, s ≤ 2*f i := ⟨k,by omega⟩
  have hc := Nat.find_spec ex
  have hle := Nat.find_min' ex (show s ≤ 2*f k by omega)
  refine ⟨Nat.find ex,hle,hc,?_⟩
  cases he : Nat.find ex with
  | zero => omega
  | succ j =>
    have hp := Nat.find_min ex (show j < Nat.find ex by omega)
    have := hm j (by omega)
    omega

def Barrier (m s : ℕ) (g : Diagram d b n) (D : Needs d b n) :=
  ∀ (R : ℕ → Finset (Old d b n)) (A : ℕ → Finset (Leaf d b n)) (k : ℕ),
    R 0 = ∅ → A 0 = ∅ → (∀ i ≤ k, g.graph.Feasible (kept (R i) (A i)) D) →
    (∀ i < k, 4*(A (i+1) \ A i).card ≤ s) →
    fee m (R k) (A k) < fee m (∅ : Finset (Old d b n)) ∅ →
    ∃ i ≤ k, 8*fee m (∅ : Finset (Old d b n)) ∅ + s ≤ 8*fee m (R i) (A i)

theorem Family.barrier {g : Diagram d b n} (w : Family ε m s g) {D} (hD : Admissible g D) :
    Barrier m s g D := by
  intro R A k _ ha hf hh hc
  have he := ((w.strict hD _ _ (hf _ le_rfl) hc).1).trans_le (card_image_le (f:=g.supplier))
  have hr : ∀ i < k, 4*(A (i+1)).card ≤ 4*(A i).card+s := by
    intro i hi
    have hu : A (i+1) ⊆ A i ∪ (A (i+1) \ A i) := by
      intro x hx
      by_cases h : x ∈ A i
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
    have := (card_le_card hu).trans (card_union_le ..)
    specialize hh i hi
    omega
  obtain ⟨i,hi,h₁,h₂⟩ := crossing (fun j => (A j).card) w.size (by simp [ha]) he hr
  have := w.pointwise hD _ _ (hf i hi) (card_image_le.trans h₂)
  exact ⟨i,hi,by omega⟩

theorem parameters (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 4 ≤ m ∧ 3 < ε*m := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3/ε)
  refine ⟨k+4,by omega,?_⟩
  have := (div_lt_iff₀ hε).mp hk
  push_cast
  linarith

theorem sizes {m d n : ℕ} (hm : 4 ≤ m) (he : 3 < ε*m)
    (hd : d=10*m) (hn : n+2=2*d) {s : ℕ} (hs : 0 < s) :
    ∃ (b : ℕ) (g : Diagram d b n), Family ε m s g := by
  let b := scale d m * s
  obtain ⟨π,hπ⟩ := expansion (d:=d) (m:=m) (s:=s) (b:=b) (by omega) (by omega) le_rfl
  obtain ⟨g,hg⟩ := diagram_of_draw π hn
  exact ⟨b,g,he,hm,hd,hn,rfl,hs,hg.symm ▸ hπ⟩

end
end Exchange
