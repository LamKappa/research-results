import RP.SF85.ProperBills
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}


abbrev Partition (V : Type) := Finset (Finset (Finset V))

def together (g : Net V E D) (P F : Finset E) (Q : Partition V) (i : Mask D) :=
  ∃ Z ∈ Q,owners g P F i ⊆ Z
def chance (a : Scene g P F h Y T) (c : Policy g P F T) (Q : Partition V) (i : Mask D) : ℚ :=
  if a.known i ∧ respects (h:=h) c i ∧ together g P F Q i then 1 else 0

omit [DecidableEq D] [Fintype E] in
theorem chance_range (a : Scene g P F h Y T) (c : Policy g P F T)
    (Q : Partition V) (i : Mask D) : 0 ≤ a.chance c Q i ∧ a.chance c Q i ≤ 1 := by
  unfold chance;split <;> norm_num

omit tune [DecidableEq D] [Fintype E] in
theorem same_pure {Q : Partition V} {n : ℕ} (hg : Grouped V n Q)
    (h₁ : owners g P F i={J}) : together g P F Q i := by
  have hx : J ∈ Q.biUnion id := hg.whole.symm ▸ mem_univ J
  obtain ⟨Z,hz,hJ⟩ := mem_biUnion.mp hx
  exact ⟨Z,hz,by rw [h₁];exact singleton_subset_iff.mpr hJ⟩

theorem for_claims (b₁ : Board a cfg s₀ τ) (c : Policy g P F T) (Q : Partition V) :
    sumOver g T (fun _ U => a.chance c Q (word g U)*s₀ (word g U)) ≤
    (∑ i ∈ Q.biUnion (a.take c),s₀ i*g.publicTime P h i)+4*periods*tiny*g.bill F := by
  have hc : Q.biUnion (a.take c) ⊆ g.labels P h := by
    intro i hi
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hi
    exact (a.takes c h).1
  let L := Q.biUnion (a.take c)
  have he := label_bill a.clock (fun i => if i ∈ L then s₀ i else 0)
  have hz : (g.labels P h).filter (fun i => i ∈ L) = L := by
    ext i;exact mem_filter.trans ⟨And.right,fun h => ⟨hc h,h⟩⟩
  simp only [ite_mul,zero_mul,← sum_filter,hz] at he
  refine le_trans ?_ (add_le_add he.le a.as_time)
  rw [← total_add]
  apply sums
  intro r hr U hu
  have hh := appears_public a.clock hr hu
  obtain ⟨h₁,h₂⟩ := b₁.prices _ hh
  have h₃ := h₂.trans (show R85.J ≤ 1 by norm_num [R85.J])
  unfold chance
  split
  next ht =>
    rw [one_mul]
    by_cases hf : a.failure (word g U)
    · rw [ite_eq_left (show word g U ∈ a.failures from mem_filter.mpr ⟨hh,ht.1,hf⟩)]
      exact h₃.trans (le_add_of_nonneg_left (by split <;> first | exact h₁ | exact le_rfl))
    obtain ⟨X,hx,hs⟩ := ht.2.2
    have hl : word g U ∈ L := mem_biUnion.mpr ⟨X,hx,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hh,⟨ht.1,hf⟩,hs⟩,ht.2.1⟩⟩
    rw [ite_eq_left hl]
    exact le_add_of_nonneg_right (by split <;> norm_num)
  rw [zero_mul]
  split_ifs <;> linarith only [h₁]

variable [Nonempty V] (b₁ : Board a cfg s₀ τ)
include b₁

theorem furnished {Q : Partition V} (hg : Grouped V cfg.b Q)
    (c : Policy g P F T) (u₁ : Supply a cfg s₀ τ) :
    sumOver g T (fun _ U => a.chance c Q (word g U)*s₀ (word g U)) +
        sumOver g T (u₁.proceeds c) ≤ (p+4*ε+4*periods*tiny)*g.bill F := by
  have hc := (u₁.clearance c b₁).total u₁.posted (u₁.cover c) b₁.fee
    ((u₁.ledger c).under_all u₁.offset) (E₀:=a.take c)
    hg (fun _ _ _ hi => (a.takes c hi).1) (fun G _ => a.jointly c G)
  change (∑ i ∈ Q.biUnion (a.take c),s₀ i*g.publicTime P h i)+
        sumOver g T (u₁.proceeds c) ≤ _ at hc
  have hv : g.volume h P ≤ g.bill F :=
    (g.vol_cover a.history g.nn (g.covers_true a.minimal.serves)).trans_eq (g.value_true _)
  linarith only [hc,for_claims b₁ c Q,b₁.totalFee,mul_le_mul_of_nonneg_left hv eps_pos.le]
end Scene
end Season
end Era
end
end R85
