import RP.SF167.Tender
import RP.SF167.Relaxation

/-! Inactive and active prefixes, including empty graphs and demand sets.
The open condition is now solely about discovering or excluding orders. -/
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {i j : Mask D} {d : D}

namespace Net
variable [Fintype E]

def Compares (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (q : Pricing.Search E D) : Prop :=
  ∀ F, g.Minimal P F → ∀ A prices K L,
    g.Groups P h A prices (realIds V (P ∪ F)) K L →
    ∃ w, Pricing.Response g P h hp q F L w

def book (a : g.HighRun P h) (q : (g.labels P h).Nonempty → Pricing.Search E D) : Market E D :=
  if hp : (g.labels P h).Nonempty then Pricing.issue g P h hp (q hp) a.actual
    else Pricing.book a.actual [] 1

theorem book_ready (hh : g.Progress P g.cost h) (a : g.HighRun P h)
    (q : (g.labels P h).Nonempty → Pricing.Search E D)
    (hq : ∀ hp, g.Compares P h hp (q hp)) (hf : g.Minimal P F) :
    let M := book a q
    M.Local g P (g.publicTime P h) (g.volume h P) ∧ Nonempty (M.Ready g P h F) := by
  dsimp only [book]
  split
  next hp =>
    obtain ⟨K,L,hl,hl',_,hc⟩ := a.analysis hh hf.serves
    obtain ⟨w,hw⟩ := hq hp _ hf _ _ _ _ hl
    exact ⟨hw.local_ok hh (a.feasible hh),hw.ready hh hf hl' hc⟩
  next hp =>
    have hz : g.volume h P = 0 := by
      rw [← labels_sum hh,not_nonempty_iff_eq_empty.mp hp,sum_empty]
    have ho : ∀ x ∈ ([] : List (Pricing.Order E D)), Pricing.accepted g P h x := by simp
    refine ⟨Pricing.valid ho hh (a.feasible hh) (by decide) (by simp [Auction.Desk.asked, massCap];norm_num)
      (by simp [Auction.totalCost,hz]),⟨⟨g.credit P F h,?_,fun _ hb _ => Bid.actual_refund hb hf hh⟩⟩⟩
    refine ⟨fun i => ⟨((g.refunds P F h hf hh).1 i).1,(((g.refunds P F h hf hh).1 i).2).trans
      (le_mul_of_one_le_left (g.public_nn P h i) (by norm_num [refundCap]))⟩,0,hz.ge,?_,?_⟩
    · have ht := (a.feasible hh).2
      rw [hz] at ht ⊢
      change g.bill a.actual ≤ _
      simp only [mul_zero,zero_add,add_zero] at ht ⊢
      exact ht.trans (mul_nonneg (by norm_num [haltWeight,z,Δ]) (g.bill_nn _))
    · rw [Pricing.value ho,Pricing.gain ho,hz]
      simp only [Auction.totalCost,Auction.totalRefund,List.map_nil,List.sum_nil,
        zero_div,mul_zero,zero_add,sub_zero]
      exact add_nonneg (mul_nonneg (by norm_num [u]) (g.bill_nn _))
        (mul_nonneg (by norm_num [compErr,ε]) (g.bill_nn _))

variable (g) (es : List E)
def ordered (a : ∀ P, g.HighRun P (g.ordinary es P))
    (q : ∀ P, (g.labels P (g.ordinary es P)).Nonempty → Pricing.Search E D) : Front E D :=
  fun P => book (a P) (q P)

theorem ordered_valid (hg : g.possible) (hall : ∀ e, e ∈ es)
    (a : ∀ P, g.HighRun P (g.ordinary es P))
    (q : ∀ P, (g.labels P (g.ordinary es P)).Nonempty → Pricing.Search E D)
    (hq : ∀ P hp, g.Compares P (g.ordinary es P) hp (q P hp)) :
    Front.Valid (g.ordered es a q) g es := by
  constructor
  · intro P
    obtain ⟨F,hf,_⟩ := g.optimal_minimal hg P
    exact (book_ready (g.ordinary_spec hg es hall P) (a P) (q P) (hq P) hf).1
  · intro P F hf
    exact (book_ready (g.ordinary_spec hg es hall P) (a P) (q P) (hq P) hf).2

theorem outcomes (hg : g.possible) (hall : ∀ e, e ∈ es)
    (a : ∀ P, g.HighRun P (g.ordinary es P))
    (q : ∀ P, (g.labels P (g.ordinary es P)).Nonempty → Pricing.Search E D)
    (hq : ∀ P hp, g.Compares P (g.ordinary es P) hp (q P hp)) :
    let Q := g.ordered es a q
    let z := (Front.randomized Q g es).totalRandom g es
    (∀ H, g.serves H → LP.projection Q g es (paidBits H)) ∧
    (∃ H, (Front.deterministic Q g es).solvesWith g es = some H ∧
      g.serves H ∧ g.forest H ∧ g.opt ∅ ∈ LP.costs Q g es ∧ g.opt ∅ ≤ g.bill H ∧
      ∀ c ∈ LP.costs Q g es, g.bill H ≤ (33567/20000)*c) ∧
    z.always (fun x => ∃ H, x = some H ∧ g.serves H ∧ g.forest H) ∧
    z.mean (fun x => g.bill (x.getD ∅)) ≤ (33567/20000)*g.opt ∅ := by
  have hv := g.ordered_valid es hg hall a q hq
  exact ⟨fun _ h => LP.all_integers hall hv h,LP.all_points hg hall hv,
    Front.random_delivery _ _ _ hg hall hv⟩

end Net
end
end R67
