import RP.SF167.IdleRevenue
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


def extraCash (b : Occ V E) := receiptValue g P F h T a.paths B.v b
theorem extra_nn (b : Occ V E) : 0 ≤ B.extraCash b := receipt_nn B.nonneg _ _

def wallet (J : Finset V) (b : Occ V E) :=
  if letter g b ∈ a.pureWords J then B.extraCash b else 0
def readyFunds (J : Finset V) := total (book g T) (B.wallet J)
theorem money_nn (J : Finset V) (b : Occ V E) : 0 ≤ B.wallet J b := by
  unfold wallet
  split
  · exact B.extra_nn b
  exact le_rfl
theorem ready_nn (J : Finset V) : 0 ≤ B.readyFunds J := total.nn fun _ _ => B.money_nn ..

def mustReturn (_a : Scene g P F h Y T) (J : Finset V) (b : Occ V E) :=
  if letter g b=finalMask g P F T J ∧ weight g F b≠1 then (1:ℚ) else 0
def upgradedReturn (J : Finset V) :=
  B.reward (finalMask g P F T J) + nonSingle g F T (finalMask g P F T J) +
    ∑ i ∈ a.designated B.v J,B.reward i

omit [Fintype E] [DecidableEq D] in
theorem sum_must (a : Scene g P F h Y T) (J : Finset V) : total (book g T) (mustReturn a J) =
    nonSingle g F T (finalMask g P F T J) := by
  rw [nonSingle,←total.within]
  exact total.eq fun b _ => by unfold mustReturn;split_ifs <;> simp_all

theorem design_basic (hi : i ∈ a.designated B.v J) : i ∈ otherBasic a J := by
  obtain ⟨hx,hy,_⟩ := mem_filter.mp hi
  have h₁ := a.pool_basic hx
  refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨h₁.1,h₁.2,(pool_mem.mp hx).1⟩⟩
  intro he
  have hh := (a.pool_basic hy).1
  rw [he,sub_self] at hh
  obtain ⟨d,hd⟩ := Net.activeD_nonempty a.history hh
  exact (mem_filter.mp hd).2 rfl

theorem upgrade_cost (ht : a.markedTree J) :
    let h := finalMask g P F T J
    p*(B.reward h+∑ i ∈ a.designated B.v J,B.reward i) +
       p*B.expenses R J ≤ p*B.capital R J+p*g.bill (R.bid J).buy-p*g.bill (tree g P F J) := by
  intro h₀
  have hq := R.special J ht
  have hB := B.miss hq.cert hq.posted hq.rank
  have hne : h₀ ∉ a.designated B.v J := fun h => (mem_erase.mp (B.design_basic h)).1 rfl
  have hs : (R.bid J).claim ⊆ exclusive g P F h J := by
    intro i hi
    refine mem_filter.mpr ⟨hq.posted hi,?_⟩
    rw [hq.claim] at hi
    rcases mem_insert.mp hi with hi|hi
    · rw [hi];exact last_private (qualified a.clock ht.1).1
    exact (pool_mem.mp (mem_filter.mp hi).1).1
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) B.fee
  rw [show (R.bid J).claim=insert h₀ (a.designated B.v J) from hq.claim,sum_insert hne] at hB
  rw [capital_rule]
  unfold reward
  rw [hq.claim] at h₁
  linarith! only [hB,h₁,mul_nonneg eps_pos.le (g.bill_nn (tree g P F J))]

theorem upgrade_step (ht : a.markedTree J) (hb : b ∈ book g T) :
    let z := (B.phase J).z
    z*(B.wantAt R .empty J b+mustReturn a J b) ≤ z*(unused g P F J (R.bid J).buy b+
        B.lossAt R J b+cushion a J b) + B.wallet J b := by
  intro z
  have h₀ := B.timing J
  have hz : 0 ≤ z := h₀.z
  have hu := unused_nn g P F J (R.bid J).buy b
  have hc := cushion_nn a J b
  have hl := B.loss_nn R b J
  have hm := B.money_nn J b
  have he := B.rests R hb (R.special J ht).sub
  unfold mustReturn
  split
  next hq =>
    have h₁ : letter g b ∈ a.pureWords J := hq.1.symm ▸ head_basic (a:=a) ht.1
    have h₂ := (mem_filter.mp h₁).2.1
    have hh : B.wantAt R .empty J b ≤ 0 := B.spare_budget R hb h₂.1 J false
    have ht' := width_positive a hb
    have hn := hq.2
    rcases (by omega : 2 < weight g F b ∨ weight g F b=2) with hx|hx
    · rw [cushion,ite_eq_left (And.intro h₁ hx)]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (add_le_add (hh.trans (add_nonneg hu hl)) le_rfl) hz) hm
    have h₃ := rebate_or_delete R ht hb hx hq.1 B.nonneg
    rcases h₃ with hv|hv
    · have ht₁ := own_width (B.resides R hb (mem_filter.mp h₁).2.2 hx.le)
      have ht₂ := paid_width g (K:=(R.bid J).buy) (X:=tree g P F J) (by
        intro e he
        obtain ⟨h,d,hd,hy⟩ := mem_filter.mp ((R.special J ht).sub he)
        exact mem_filter.mpr ⟨h,(g.owned a.minimal a.routing h hy).symm.trans (R.owner J d hd)⟩) b
      rw [ht₁,hx,Nat.cast_ofNat] at ht₂
      have h₄ : (weight g (R.bid J).buy b:ℚ) ≤ 1 := by exact_mod_cast hv
      apply le_add_of_le_of_nonneg _ hm
      apply mul_le_mul_of_nonneg_left _ hz
      unfold unused
      linarith only [ht₂,h₄,hh,hl,hc]
    have h₄ : z ≤ B.wallet J b := by rw [wallet,ite_eq_left h₁];exact h₀.cheap.trans hv
    have hx := mul_nonneg hz (add_nonneg (add_nonneg hu hl) hc)
    linarith only [h₄,hx,mul_nonpos_of_nonneg_of_nonpos hz hh]
  rw [add_zero]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
     (he.trans (le_add_of_nonneg_right hc)) hz) hm

end Brief
end
end R67.Era.Season.Scene
