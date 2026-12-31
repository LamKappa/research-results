import DD.Quad.Common
import DD.Quad.Sparse
import DD.Quad.Typical

/-! The alternatives in §3.2. The weak case uses the opening excess
itself if the small triple prevents pricing by D₁ alone. -/
namespace DD.Four
open DD.Price DD.Clock Finset
noncomputable section
variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V}
    {x : ι → ℝ} {A X : Finset V} {a b c d : V}

theorem lower_cases (h : Twig.Rates J G x A) (xa : X ⊆ A) (l : 69/50 ≤ mu J G x X)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) :
    strong.need (mu J G x X) ≤ full strong J G x a b c d ∧
    (weak.need (mu J G x X) ≤ full weak J G x a b c d ∨
      weak.need (mu J G x X) ≤ deficit (mu J G x X) * Price.G 2) := by
  have p := integral strong goodStrong h.toCover (xa ha) (xa hb) (xa hc) (xa hd)
  have q := integral weak goodWeak h.toCover (xa ha) (xa hb) (xa hc) (xa hd)
  have go (m : ℝ) (sub : m ≤ mu J G x X) (small : m ≤ 8/5)
      (z : LowTriple J G x A {a,b,c,d} m) :
      strong.need (mu J G x X) ≤ full strong J G x a b c d ∧
      (weak.need (mu J G x X) ≤ full weak J G x a b c d ∨
        weak.need (mu J G x X) ≤ deficit (mu J G x X) * Price.G 2) := by
    refine ⟨sparse_strong z l sub small p,?_⟩
    rcases le_total (mu J G x X) (7/4) with a|a
    · right; rw [deficit,max_eq_right (by linarith : 0 ≤ 2-mu J G x X),mul_comm]
      exact weak_discount l a
    · exact Or.inl (sparse_weak z a small q)
  rcases le_total (8/5) (mu J G x {b,c,d}) with u|u
  · rcases le_total (8/5) (mu J G x {a,c,d}) with v|v
    · rcases le_total (8/5) (mu J G x {a,b,d}) with w|w
      · rcases le_total (8/5) (mu J G x {a,b,c}) with y|y
        · exact ⟨regular strong goodStrong h xa l ha hb hc hd u v w y,
            Or.inl (regular weak goodWeak h xa l ha hb hc hd u v w y)⟩
        · exact go _ (h.toCover.mono (by simp [insert_subset_iff,ha,hb,hc])) y
            (small_from h (xa ha) (xa hb) (xa hc) (xa hd))
      · apply go _ (h.toCover.mono (by simp [insert_subset_iff,ha,hb,hd])) w
        rw [show ({a,b,c,d}:Finset V) = {a,b,d,c} by ext;simp;tauto]
        exact small_from h (xa ha) (xa hb) (xa hd) (xa hc)
    · apply go _ (h.toCover.mono (by simp [insert_subset_iff,ha,hc,hd])) v
      rw [show ({a,b,c,d}:Finset V) = {a,c,d,b} by ext;simp;tauto]
      exact small_from h (xa ha) (xa hc) (xa hd) (xa hb)
  · apply go _ (h.toCover.mono (by simp [insert_subset_iff,hb,hc,hd])) u
    rw [show ({a,b,c,d}:Finset V) = {b,c,d,a} by ext;simp;tauto]
    exact small_from h (xa hb) (xa hc) (xa hd) (xa ha)

/-- An explicit integrable lower function, not an assumption of measurability. -/
def Earn (f : ℝ → ℝ) (amt : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (a : ℝ), Area 0 cut g a ∧ amt ≤ a ∧ ∀ t, 0 ≤ t → t ≤ cut → g t ≤ f t

theorem Earn.mono {f g : ℝ → ℝ} {u v : ℝ}
    (h : Earn f u) (p : ∀ t, 0 ≤ t → t ≤ cut → f t ≤ g t) (le : v ≤ u) : Earn g v := by
  obtain ⟨k,b,area,pay,sub⟩ := h
  exact ⟨k,b,area,le.trans pay,fun t l r => (sub t l r).trans (p t l r)⟩

def charge (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) (A : Finset V)
    (a b c d : V) (rate : ℝ → ℝ) (t : ℝ) :=
  let q2 := q t^2
  let pair := avg J G x t A (clear {c,d})
  avg J G x t A (clear {a,b,c,d}) - q2 * pair + rate t * q2 * (pair-q2)

theorem four (h : Twig.Rates J G x A) (xa : X ⊆ A) (l : 69/50 ≤ mu J G x X)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) :
    Earn (charge J G x A a b c d (fun _ => 1)) (4/3*Δ (mu J G x X)+1/10*θ (mu J G x X)) ∧
    Earn (charge J G x A a b c d p) (4/3*Δ (mu J G x X)+36/1000*θ (mu J G x X)) := by
  have g := h.toCover
  have id : ({a,b} ∪ {c,d} : Finset V) = {a,b,c,d} := by ext;simp;tauto
  have base (t : ℝ) (ht : 0 ≤ t) := common_clear h xa ha hb (Y:={c,d})
    (by simp [insert_subset_iff,hc,hd]) ht
  obtain ⟨s,u⟩ := lower_cases h xa l ha hb hc hd
  refine ⟨⟨_,_,integral strong goodStrong g (xa ha) (xa hb) (xa hc) (xa hd),?_,?_⟩,?_⟩
  · simpa only [Row.need,show strong.v = 1/10 by norm_num [strong]] using s
  · intro t _ _
    simp only [charge,net,strong,decay_zero]
    exact le_of_eq (by ring)
  rcases u with f|f
  · refine ⟨_,_,integral weak goodWeak g (xa ha) (xa hb) (xa hc) (xa hd),f,?_⟩
    intro t ht _
    have v := base t ht
    rw [id] at v
    have n : 0 ≤ deficit (mu J G x X) * (t*decay 2 t) :=
      mul_nonneg (le_max_left ..) (mul_nonneg ht (decay_pos 2 t).le)
    have j := mul_nonneg (q_pos ht) (n.trans v)
    simp only [net,weak,charge,p,q] at j ⊢
    linarith only [j]
  · refine ⟨_,_,(G_formula (by norm_num : (0:ℝ)<2)).scale (deficit (mu J G x X)),f,?_⟩
    intro t ht _
    have v := base t ht
    rw [id] at v
    unfold charge
    apply v.trans
    apply le_add_of_nonneg_right
    apply mul_nonneg (mul_nonneg (p_pos t).le (sq_nonneg _))
    rw [pair_clear g (xa hc) (xa hd)]
    linarith only [excess_nn g ht (xa hc) (xa hd)]
end
end DD.Four
