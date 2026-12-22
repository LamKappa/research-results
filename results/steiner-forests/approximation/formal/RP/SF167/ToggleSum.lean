import RP.SF167.TogglePrice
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
variable {go : Bool}


theorem paid_gain (hi : i ∈ B.liveAct R J) :
    total (timesOf g T i) (fun b => B.mustPay R J true b-idleAt a J b) =
      B.activation R J i+Pricing.fraction g P h i*g.publicTime P h i := by
  have hy := (mem_filter.mp (mem_filter.mp hi).1).2
  rw [B.active_gain R hi,sub_add_cancel]
  have h₀ := profile_sum (g:=g) (F:=F) (H:=B.trunk R J) (T:=T) (i:=i)
    (Stats.vector (-1) 1 1 0)
  apply Eq.trans _ (h₀.trans ?_)
  · apply total.eq
    intro b hb
    have hq : a.early (letter g b) J := (mem_times.mp hb).2.symm ▸ hy
    simp only [mustPay,ite_true,idleAt,hy,no_spare hq,false_or,true_and,
      (mem_times.mp hb).2,ite_eq_left hi]
    unfold classify weight
    split_ifs <;> norm_num [Stats.vector]
    omega
  simp only [Stats.sum,Stats.vector,counts]
  ring

theorem chosen_improvement (J : Finset V) :
    B.totals R J+B.gain R J + total (book g T)
      (fun b => B.collateral R J true (letter g b)) ≤
        total (book g T) (B.mustPay R J true) := by
  have ht : total (book g T) (fun b => B.mustPay R J true b-idleAt a J b) =
      (∑ i ∈ B.liveAct R J,(B.activation R J i+Pricing.fraction g P h i*g.publicTime P h i)) := by
    rw [total.split a.clock]
    have he : B.liveAct R J ⊆ g.labels P h :=
      (filter_subset ..).trans (filter_subset ..)
    refine Eq.trans (sum_subset (f:=fun i => total (timesOf g T i)
      (fun b => B.mustPay R J true b-idleAt a J b)) he ?_).symm ?_
    · intro i _ hn
      apply sum_eq_zero
      intro b hb
      simp [mustPay,(mem_times.mp hb).2,hn]
    exact sum_congr rfl fun _ hi => B.paid_gain R hi
  rw [total.sub,B.idle_total R,sum_add_distrib,← B.collect_gain R] at ht
  linarith only [ht,B.credit_limit R J]

def stronger (J : Finset V) := decide (B.reserve R J ≤ B.gain R J)

theorem scheduled (J : Finset V) :
    B.oddSmooth R J + total (book g T)
      (fun b => B.collateral R J (B.stronger R J) (letter g b)) ≤
        total (book g T) (B.mustPay R J (B.stronger R J)) := by
  rw [oddSmooth]
  by_cases hx : B.reserve R J ≤ B.gain R J
  · rw [stronger,decide_eq_true hx,max_eq_left hx]
    exact B.chosen_improvement R J
  rw [stronger,decide_eq_false hx,max_eq_right (le_of_not_ge hx),←(B.three_modes R J).2.2]
  simp [collateral,mustPay,total,earnings]

theorem active_reason (hb : b ∈ book g T) (hy : 0 < B.mustPay R J go b) :
    foreign a J (letter g b) ∧ B.mustPay R J go b ≤ 2 := by
  cases go
  · refine ⟨?_,(B.want_pos R hb .empty J).2⟩
    change 0 < B.wantAt R .empty J b at hy
    unfold wantAt at hy
    split at hy
    next hx => exact pure_lost hx
    split at hy
    next h => exact h.2.1
    exact (lt_irrefl _ hy).elim
  simp only [mustPay,ite_true] at hy ⊢
  by_cases hx : letter g b ∈ B.liveAct R J
  · refine ⟨pure_lost (mem_filter.mp (mem_filter.mp hx).1).2,?_⟩
    rw [ite_eq_left hx]
    split <;> norm_num
  rw [ite_eq_right hx,idleAt] at hy ⊢
  split at hy
  next h =>
    rw [ite_eq_left h]
    exact ⟨h.elim And.left (fun h => pure_lost h.1),by norm_num⟩
  exact (lt_irrefl _ hy).elim
end Brief
end
end R67.Era.Season.Scene
