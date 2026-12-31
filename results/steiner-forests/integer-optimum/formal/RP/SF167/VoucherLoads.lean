import RP.SF167.VoucherCuts
namespace R67.Net
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype D] [DecidableEq R]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {m : R → ℚ}
    {part : R → Finset E} {lead : Finset V → Mask D}
    {hist : History E} {K : Mask D → Finset R} {l r : Mask D → Mask D}
    {key : Mask D → D} {x : R → Mask D → ℚ}
    {L C : Finset (Mask D)} {i : R} {j z : Mask D}

namespace Receipts
variable (h : g.GeneralRows P F s Z A U T part m lead K l r)
    (a : g.Receipts P F s Z A U T part K l r hist key x)
    {B H : Finset R}


include h in
omit [DecidableEq V] [DecidableEq R] in
theorem closed_pair (hi : i ∈ K (g.word Z i)) (hh : touched C l r (g.word Z i))
    {X : Submodule Bit (Mask D)}
    (hc : ∀ z ∈ C,z ∈ X) (hw : g.word Z i ∈ X) :
    2*(Z i).len ≤ g.deletedCharge Z (zone F s X) i := by
  let j := g.word Z i
  have hn : (K j).Nonempty := ⟨i,hi⟩
  have he := h.split j hn
  have hd : l j ≠ r j := by
    intro ht
    apply h.present hn
    rw [ht,Binary.twice] at he
    exact he.symm
  have hh' : l j ∈ X ∧ r j ∈ X := by
    change j ∈ X at hw
    rw [← he] at hw
    rcases hh with hh|hh
    · exact ⟨hc _ hh,(Submodule.add_mem_iff_right _ (hc _ hh)).mp hw⟩
    exact ⟨(Submodule.add_mem_iff_left _ (hc _ hh)).mp hw,hc _ hh⟩
  have hp : ∀ v ∈ ({l j,r j} : Finset (Mask D)), ∃ e ∈ zone F s X,
      g.jump (Z i).cut e ≠ 0 ∧ s e = v := by
    intro v hv
    obtain ⟨e,he,he',hg⟩ := h.side j i hi v hv
    refine ⟨e,zone_in.mpr ⟨he,?_⟩,hg,he'⟩
    rw [he']
    simp only [mem_insert,mem_singleton] at hv
    exact hv.elim (fun he => he.symm ▸ hh'.1) (fun he => he.symm ▸ hh'.2)
  simpa [hd] using distinct_charges hp

include h a in
theorem loads (hh : H ⊆ U) (hb : B ⊆ T)
    (hg : ∀ z ∈ checks A x L, z ∈ rows s G)
    (hs : ∀ i ∈ H, g.word Z i ∈ rows s G)
    (hk : ∀ i ∈ B, settled (g.word Z) (checks A x L) l r K i → g.word Z i ∈ rows s G)
    (hi : i ∈ A) :
    let n := boostRate (g.word Z) (checks A x L) l r K
    (∑ j ∈ L,x i j) + (if i ∈ H then (Z i).len else 0) +
      (if i ∈ B then n i*(Z i).len/4 else 0) ≤
        g.deletedCharge Z (zone F s (rows s G)) i +
        (if i ∈ alive B part G s then n i*(Z i).len/4 else 0) := by
  intro n
  let J := zone F s (rows s G)
  have hg' : ∀ e ∈ F, s e ∈ checks A x L → e ∈ J :=
    fun e he hev => zone_in.mpr ⟨he,hg _ hev⟩
  have hit (ht : ∃ e ∈ J, g.jump (Z i).cut e ≠ 0) :
      (Z i).len ≤ g.deletedCharge Z J i := by
    obtain ⟨e,he,hj⟩ := ht
    rw [←g.charge_eq (z:=Z i) hj]
    exact single_le_sum (f:=g.charge (Z i)) (fun e _ => g.charge_nn _ _) he
  have h₀ := a.pay_only hi hg'
  by_cases bt : i ∈ B
  · have hn : i ∉ H := fun he => disjoint_left.mp h.dis (hh he) (hb bt)
    rw [ite_eq_right hn,ite_eq_left bt,add_zero]
    split
    · exact add_le_add h₀ le_rfl
    next he =>
      rw [add_zero]
      refine pay_shared h a (hb bt) hg' (hit ((h.cn.mono hb).vanished bt he)) ?_
      exact fun ht => closed_pair h ht.1 ht.2 hg (hk _ bt ht)
  have he : i ∉ alive B part G s := fun hi' => bt (mem_filter.mp hi').1
  rw [ite_eq_right bt,ite_eq_right he,add_zero,add_zero]
  split
  next ht =>
    simp only [a.quiet i (hh ht),sum_const_zero,zero_add]
    apply hit
    obtain ⟨e,he,hj,hv⟩ := h.single i (hh ht)
    exact ⟨e,zone_in.mpr ⟨he,hv.symm ▸ hs _ ht⟩,hj⟩
  exact (add_zero _).trans_le h₀

end Receipts
end
end R67.Net
