import RP.SF165.Supply.Ordinary
import RP.SF165.Supply.Revenue

/-! Ordinary concurrent orders. One admissible set of base rows and
one of the two public menus fixes a single common comparison, even if
some owners choose to submit no optional names. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

open R67.Era (Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub profile profile_total classify)
open R67.Era.Season (Scene timely)
variable [q₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {L : Finset E} {α : Mask D → Bool} {z₀ : Finset V → ℚ} {o : Occ V E}

open R67.Era (count parent_part)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)

variable {a : Batch g P F h Y T s b full H}

namespace Ordinary
variable {names : Finset V → Finset D} {k : Kind} {O : Finset (Finset V)}
    (u : Ordinary c s b names)
include u

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] u in
theorem on_shelf {take : Finset V → Mask D → Prop} :
    i ∈ advertised c s b names k take J ↔
    i ∈ young c J ∧ i ∈ b.enabled ∧ take J i ∧ (k.all=false → enter c (names J) s i) ∧
      silentOn (names J) i := mem_filter

theorem all_keys (take : Finset V → Mask D → Prop) (J : Finset V)
    (p : (u.orderBook .full take J).State) (I : Finset (Mask D))
    (hv : Credit c J (names J) (u.orderBook .full take J) p I) :
    listed c J (names J) s b (take J) ≤
      (u.orderBook .full take J).income p I + total (book g T) (extra c J (names J) ∅) := by
  apply hv.all_rows rfl (take J)
  intro i
  change i ∈ advertised c s b names .full take J ↔ _
  rw [on_shelf]
  constructor
  · rintro ⟨hy,hi,ht,_,hr⟩
    exact ⟨hy,hi,ht,hr,fun d h => (notMem_empty d h).elim⟩
  rintro ⟨hy,hi,ht,hr,_⟩
  exact ⟨hy,hi,ht,fun h => by contradiction,hr⟩

theorem first_keys (go : Finset V → Bool) (J : Finset V)
    (p : (u.orderBook .preferred (fun K _ => go K=true) J).State) (I : Finset (Mask D))
    (hv : Credit c J (names J) (u.orderBook .preferred (fun K _ => go K=true) J) p I) :
    firstDue c J (names J) s b (go J) ≤
      (u.orderBook .preferred (fun K _ => go K=true) J).income p I +
        total (book g T) (extra c J (names J) ∅) := by
  unfold firstDue
  split
  next h =>
    apply hv.priority_rows rfl b
    intro i hi hh ht hs _
    exact on_shelf.mpr ⟨hi,hh.1,h,fun _ => ⟨hh.2,ht⟩,hs⟩
  next hn =>
    have hi : I=∅ := eq_empty_iff_forall_notMem.mpr fun _ he =>
      hn (on_shelf.mp (hv.sub he)).2.2.1
    exact hv.resting_rows rfl hi ((u.stem .preferred (fun K _ => go K=true) J).roots_only
      c.clock p hi)

variable [Fintype E] [Nonempty V]

theorem compare (hk : k.base=false) (ht : 0≤τ) (hd : Denied g P h s τ b k)
    (hO : O.card ≤ Grades.groups Grades.seats)
    (hB : B ⊆ g.labels P h) (hm : Port.Resolves (O.biUnion names) B)
    (take : Finset V → Mask D → Prop) (v : Finset V → ℚ)
    (hv : ∀ J (p : (u.orderBook k take J).State) (I : Finset (Mask D)),
      Credit c J (names J) (u.orderBook k take J) p I →
        v J ≤ (u.orderBook k take J).income p I + total (book g T) (extra c J (names J) ∅)) :
    gross g P h s B + (∑ J ∈ O,v J) ≤
      (∑ J ∈ O,capital c J τ)+(B.card:ℚ)*τ/Cfg.phys := by
  obtain ⟨p,I,hp,hineq⟩ := hd.original (u.table k take hk hO hB hm)
  have hreceipts (J) (hj : J ∈ O) : Credit c J (names J) (u.orderBook k take J) (p J) (I J) :=
    ⟨u.rule k take J,(hp J hj).1,(hp J hj).2⟩
  have hsum := sum_le_sum (s:=O) fun J hj =>
    (hv J (p J) (I J) (hreceipts J hj)).trans
      (add_le_add le_rfl (local_exception c J _ (u.small J)))
  have hi : (∑ J ∈ O,((I J).card:ℚ)) ≤ ∑ J ∈ O,((young c J).card:ℚ) :=
    sum_le_sum fun J hj => Nat.cast_le.mpr (card_le_card ((hp J hj).1.trans (filter_subset ..)))
  have hcost := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi ht) phys_pos.le
  have he (J) (_ : J ∈ O) : g.bill (u.orderBook k take J).carrier=g.bill (tree g P F J) := rfl
  rw [sum_congr rfl he] at hineq
  rw [sum_add_distrib] at hsum
  simp only [gross,capital,expense,sum_add_distrib,←mul_sum,div_eq_mul_inv,←sum_mul]
  rw [←mul_sum] at hsum
  unfold Cfg.phys at *
  linarith only [hineq,hsum,hcost]

theorem full_list (ht : 0≤τ) (hd : Denied g P h s τ b .full)
    (hO : O.card ≤ Grades.groups Grades.seats)
    (hB : B ⊆ g.labels P h) (hm : Port.Resolves (O.biUnion names) B)
    (take : Finset V → Mask D → Prop) :
    gross g P h s B + (∑ J ∈ O,listed c J (names J) s b (take J)) ≤
      (∑ J ∈ O,capital c J τ)+(B.card:ℚ)*τ/Cfg.phys :=
  u.compare rfl ht hd hO hB hm take _ (u.all_keys take)

theorem preferred (ht : 0≤τ) (hd : Denied g P h s τ b .preferred)
    (hO : O.card ≤ Grades.groups Grades.seats)
    (hB : B ⊆ g.labels P h) (hm : Port.Resolves (O.biUnion names) B)
    (go : Finset V → Bool) :
    gross g P h s B + (∑ J ∈ O,firstDue c J (names J) s b (go J)) ≤
      (∑ J ∈ O,capital c J τ)+(B.card:ℚ)*τ/Cfg.phys :=
  u.compare rfl ht hd hO hB hm _ _ (u.first_keys go)

end Ordinary
end
end R65.Supply.Pins
