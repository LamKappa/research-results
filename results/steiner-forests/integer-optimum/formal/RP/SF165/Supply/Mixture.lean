import RP.SF165.Supply.Partial
import RP.SF165.Supply.Shift
import RP.SF165.Supply.Integral
import RP.SF165.Supply.Timed

/-! The same two complete partitions are valid in the full-list and
the priority comparison. Apply their bounds with the common actions
before mixing. Never choose a new partition at an individual row. -/
namespace R65.Supply.Period
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene (Partition together)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)
open R65.Supply.Pins (Ordinary Credit Denied span fullDues capital purse gross)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j : Mask D} {I B S : Finset (Mask D)}
    {s : Mask D → ℚ} {τ v : ℚ} {b : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {N : Finset V → Finset D} {Q : Partition V}
    {z : Mask D → Rate.Action} {O : Finset (Finset V)}

open R67.Era.Season.Scene.Brief (withinOwners switchable add_private incomeKnown)
open R67.Era.Season.Scene (bi_cost)
open R67.Era.Docket (Grouped)
variable {X : Finset (Finset V)} {b₀ : Mask D → ℚ} {W κ : Finset V → ℚ}

open Pins (firstDue singlesDue raised doubleDue wallet)
variable {Q' : Partition V} {e : Finset V → ℚ}

def fixedCost (c : Scene g P F h Y T) (N : Finset V → Finset D)
    (s : Mask D → ℚ) (b : ListOf D) (τ : ℚ) :=
  ∑ J,(purse c J τ-(singlesDue c J (N J)+raised c J (N J) s b))
def listCost (c : Scene g P F h Y T) (N : Finset V → Finset D)
    (s : Mask D → ℚ) (z : Mask D → Rate.Action) (τ : ℚ) :=
  ∑ J,(Cfg.Q*purse c J τ-first c J (N J) s z)

omit prec₀ in
theorem compose {m n l d f : ℚ}
    (h₁ : Cfg.Q*m ≤ l+Cfg.Q*f) (h₂ : Cfg.Q*n ≤ l+Cfg.Q*f)
    (h₃ : m ≤ d+f) (h₄ : n ≤ d+f) :
    (1-Cfg.o-Cfg.b3)*m+Cfg.b3*n ≤ l+Cfg.β*d+(1-Cfg.o)*f := by
  have hβ : 0≤Cfg.β := by norm_num [Cfg.β,Cfg.Q,Cfg.o]
  rcases le_total m n with h|h
  · have hh := mul_le_mul_of_nonneg_left h (by norm_num [Cfg.o,Cfg.b3] :
      0 ≤ 1-Cfg.o-Cfg.b3)
    have hn := mul_le_mul_of_nonneg_left h₄ hβ
    unfold Cfg.β at hn ⊢
    linarith only [h₂,hh,hn]
  have hh := mul_le_mul_of_nonneg_left h (by norm_num [Cfg.b3] : 0 ≤ Cfg.b3)
  have hm := mul_le_mul_of_nonneg_left h₃ hβ
  unfold Cfg.β at hm ⊢
  linarith only [h₁,hh,hm]

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem all_hours (c : Scene g P F h Y T) (Q : Partition V)
    (s : Mask D → ℚ) (e : Finset V → ℚ) :
    (∑ i ∈ g.labels P h,Ledger.anchor c Q s e i*g.publicTime P h i) =
      (1-Cfg.o-Cfg.b3)*combinedBase c s c.baseGroups +
      Cfg.b3*combinedBase c s Q +
      ∑ i ∈ withinOwners c c.baseGroups,survive g P F e i*reward g P h s i := by
  have hx (Q : Partition V) : (g.labels P h).filter (fun i => i ∈ withinOwners c Q)=
      withinOwners c Q := by rw [filter_mem_eq_inter];exact inter_eq_right.mpr (filter_subset ..)
  have he (i : Mask D) :
      (1-Cfg.b3-Ledger.largest g P F e i)*s i*g.publicTime P h i =
        (1-Cfg.o-Cfg.b3)*(s i*g.publicTime P h i)+survive g P F e i*reward g P h s i := by
    unfold survive reward;ring
  simp only [Ledger.anchor,add_mul,ite_mul,zero_mul,sum_add_distrib,←sum_filter,hx,he]
  simp only [combinedBase,incomeKnown,surplus,mul_assoc,←mul_sum]
  ring

variable [Fintype E] [Nonempty V]

theorem same_rows (u : Ordinary c s b N) (hp : ∀ J,c.pivot J ⊆ N J)
    (hz : Ledger.Pays g P h b s z) (hτ : 0≤τ) (hd : ∀ k,Denied g P h s τ b k)
    (hg : Grouped V (Grades.groups Grades.seats) Q) :
    Cfg.Q*combinedBase c s Q ≤ listCost c N s z τ+Cfg.Q*fee g P h τ ∧
      combinedBase c s Q ≤ fixedCost c N s b τ+fee g P h τ := by
  have hq : 0 ≤ Cfg.Q := by norm_num [Cfg.Q]
  let d := b.packet 0 center
  constructor
  · obtain ⟨a⟩ := ticks hz
    have ht := Limit.make (N:=N) (s:=s) (c:=c) hτ hq
      (κ:=fun J => first c J (N J) s z)
      (fun _ hO _ hB hm => a.priced u hz hτ (hd .full) hO hB hm)
    exact ht.offer hq hp u.books.market hτ hg d
  have h₁ := choice u hτ (hd .preferred) (fun _ => true)
  have ht : Limit g P h N (fun i => 1*netPay g P h s τ i)
      (fun J => purse c J τ-(singlesDue c J (N J)+raised c J (N J) s b)) := by
    simpa only [firstDue,ite_true,one_mul] using! h₁
  simpa only [fixedCost,one_mul] using ht.offer zero_le_one hp u.books.market hτ hg d

theorem same_periods (u : Ordinary c s b N) (hp : ∀ J,c.pivot J ⊆ N J)
    (hz : Ledger.Pays g P h b s z) (hτ : 0≤τ) (hd : ∀ k,Denied g P h s τ b k)
    (hg : Grouped V (Grades.groups Grades.seats) c.baseGroups)
    (hg' : Grouped V (Grades.groups Grades.seats) Q)
    (he : ∀ J,e J ≤ Cfg.o) :
    (∑ i ∈ g.labels P h,Ledger.anchor c Q s e i*g.publicTime P h i) +
      (∑ J,(first c J (N J) s z + wallet c J (N J) s b τ (e J))) ≤
      (∑ J,purse c J τ)+2*fee g P h τ := by
  obtain ⟨h₁,h₂⟩ := same_rows u hp hz hτ hd hg
  obtain ⟨h₃,h₄⟩ := same_rows u hp hz hτ hd hg'
  have hx := compose h₁ h₃ h₂ h₄
  have hv := partial_period u hτ (hd .preferred) hp hg he
  have hq (J) : first c J (N J) s z+wallet c J (N J) s b τ (e J)=
      purse c J τ-(Cfg.Q*purse c J τ-first c J (N J) s z)-
      Cfg.β*(purse c J τ-(singlesDue c J (N J)+raised c J (N J) s b))-
      (Cfg.o-e J)*(purse c J τ-strongest c J (N J) s b) := by
    unfold wallet strongest Cfg.β;ring
  rw [all_hours c Q s e,sum_congr rfl (fun J _ => hq J),
    sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum]
  have ha : 0 ≤ fee g P h τ :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hτ) phys_pos.le
  have hb := mul_nonneg (by norm_num [Cfg.o] : 0≤Cfg.o) ha
  unfold fixedCost listCost at hx
  linarith only [hx,hv,hb]

end
end R65.Supply.Period
