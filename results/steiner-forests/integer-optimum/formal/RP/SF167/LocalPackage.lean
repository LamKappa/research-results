import RP.SF167.Allowance
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}
variable {I : Finset (Mask D)} {primary : Bool} {run : Finset V → Bool}


def available (i : Mask D) := prizes g P h B.s B.tol i / p
def offer (primary : Bool) (run : Finset V → Bool) (J : Finset V) :=
  B.capital R J-B.earnings R (style primary run J) J
def reward (i : Mask D) := B.s i*g.publicTime P h i

theorem available_nn (i : Mask D) : 0 ≤ B.available i :=
  div_nonneg (le_max_left ..) p_pos.le

theorem rescale_cost (hi : I ⊆ g.labels P h) :
    (∑ i ∈ I,B.reward i) ≤ (∑ i ∈ I,B.available i)+2*ε*g.bill F := by
  apply le_of_mul_le_mul_left _ p_pos
  have ht := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hi)) B.fee).trans_eq B.cost
  have hv := ht.trans (mul_le_mul_of_nonneg_left a.vol_le eps_pos.le)
  have hf := mul_le_mul_of_nonneg_right caps.2.2.1.le (mul_nonneg eps_pos.le (g.bill_nn F))
  apply (B.sum_prize I).trans
  rw [mul_add,mul_sum]
  apply add_le_add
  · exact sum_le_sum fun _ _ => (mul_div_cancel₀ _ p_pos.ne').symm.le
  linarith only [hv,hf]

theorem entry_cap (hs : I ⊆ B.chosen R (style primary run J) J) :
    (B.folder R primary run).bill J (prizes g P h B.s B.tol) I ≤
      p*B.offer R primary run J := by
  have hv : I ⊆ exclusive g P F h J := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp (hs hi)).1,(B.entry_early R (hs hi)).1⟩
  rw [offer,mul_sub,capital_rule]
  have h₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hv)) B.fee
  linarith only [h₀,B.combined R hs]

theorem group_funded [Nonempty V] (primary : Bool) (run : Finset V → Bool)
    {S : Finset (Finset V)} (hc : S.card ≤ cfg.b) (hi : I ⊆ g.labels P h)
    (hv : Port.Resolves (S.biUnion R.names) I) :
    (∑ i ∈ I,B.available i) ≤ ∑ J ∈ S,B.offer R primary run J := by
  obtain ⟨C,hC,he⟩ := B.clearance R primary run S hc I hi hv
  apply le_of_mul_le_mul_left _ p_pos
  rw [mul_sum,mul_sum]
  simp only [available,mul_div_cancel₀ _ p_pos.ne']
  exact he.trans (sum_le_sum fun _ h => B.entry_cap R (hC _ h))

theorem grouped [Nonempty V] (primary : Bool) (run : Finset V → Bool)
    {Q : Partition V} (hQ : Docket.Grouped V cfg.b Q) (O : Finset (Finset V))
    (M : Finset (Finset V) → Finset (Mask D))
    (hm : ∀ S ∈ Q,M S ⊆ g.labels P h)
    (hv : ∀ S ∈ Q, Port.Resolves ((S ∩ O).biUnion R.names) (M S))
    (hu : I ⊆ Q.biUnion M) :
    (∑ i ∈ I,B.available i) ≤ ∑ J ∈ O,B.offer R primary run J := by
  have h₁ := (sum_le_sum_of_subset_of_nonneg (f:=B.available) hu
    (fun _ _ _ => B.available_nn _)).trans (bi_cost _ B.available_nn M Q)
  have h₂ := sum_le_sum (s:=Q) fun S hs => B.group_funded R primary run
    ((card_le_card (show S ∩ O ⊆ S from inter_subset_left)).trans (hQ.small S hs))
    (hm S hs) (hv S hs)
  refine (h₁.trans h₂).trans_eq ?_
  have he := hQ.add fun J => if J ∈ O then B.offer R primary run J else 0
  simpa only [← sum_filter,filter_mem_eq_inter,univ_inter] using he
end Brief
end
end R67.Era.Season.Scene
