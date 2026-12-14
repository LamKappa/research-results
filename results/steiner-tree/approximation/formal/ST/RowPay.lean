import ST.Refund
namespace ST.Deal
open Local

variable {j : Lane} {t m z s d : ℕ} {r : Flags} {o : Outcome} {u : Source}

set_option maxHeartbeats 2200000 in
theorem Lane.raw_real (h : j.Proper t m) (d : ℕ) (u : Source)
    (zz : j = .r → u = .slide → 3≤t) (nq : j = .q → u ≠ .slide) :
    benefit (j.record d t m) u = (j.raw t u : ℝ) := by
  have hp : j = .p → t=2 := fun eq => (h.2.2.2 (.inl eq)).symm.trans (by rw [eq];rfl)
  have hq : j = .q → t=1 := fun eq => (h.2.2.2 (.inr eq)).symm.trans (by rw [eq];rfl)
  cases j <;> cases u <;>
    simp only [benefit,record,g,gr,slip,M0,N0,alpha,back,turn,raw,unit,bump,drift,
      ite_true,Bool.false_eq_true,ite_false,gap,cap] <;>
    push_cast <;> first
    | exact (nq rfl rfl).elim
    | ring1
    | rw [max_eq_right (zz rfl rfl)];ring
    | rw [hp rfl];norm_num [inv]
    | rw [hq rfl];norm_num [inv]

theorem Lane.surplus (h : j.Proper t m) (d : ℕ) (ok : possible r o u)
    (drop : j.Changed r o t z s) :
    benefit (j.record d t m) u ≤ (diff t s z:ℝ) := by
  by_cases q : j = .q ∧ u = .slide
  · obtain ⟨rfl,rfl⟩ := q
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨n,k,hk,rfl,rfl,rfl⟩ := drop
    have tq : 1=n+1 := h.2.2.2 (.inr rfl)
    rw [show n=0 by omega,show k=0 by omega]
    have a : diff (0+Lane.q.core) (0+Lane.q.after ⟨false,false,true,false⟩ .slide)
        (0-0+Lane.q.lost ⟨false,false,true,false⟩) = -1/2 := by decide +kernel
    rw [a]
    norm_num [benefit,slip,Lane.record,Lane.unit]
  by_cases big : j = .r → u = .slide → 3≤t
  · rw [Lane.raw_real h d u big (fun e f => q ⟨e,f⟩)]; exact_mod_cast Lane.raw_le ok drop
  push Not at big
  obtain ⟨rfl,rfl,hb⟩ := big
  obtain ⟨rfl,rfl⟩ := ok
  have t2 : t=2 := by have := (show 2≤t from h.1);omega
  rw [Lane.small_slide drop t2,t2]
  norm_num [benefit,slip,Lane.record,Lane.unit,cap,inv]

theorem total_surplus {E : Type} {S : Finset E} {c : E → ℝ}
    (hc : ∀ e ∈ S, 0 ≤ c e)
    (lane : E → Lane) (load floor lost remain : E → ℕ)
    (d : ℕ) (ok : possible r o u)
    (size : ∀ e ∈ S, (lane e).Proper (load e) (floor e))
    (drop : ∀ e ∈ S, (lane e).Changed r o (load e) (lost e) (remain e)) :
    benefit (many S c (fun e => (lane e).record d (load e) (floor e))) u ≤
      ∑ e ∈ S, (diff (load e) (remain e) (lost e) : ℝ) * c e := by
  rw [benefit_many]
  exact Finset.sum_le_sum fun e he =>
    mul_le_mul_of_nonneg_right (Lane.surplus (size e he) d ok (drop e he)) (hc e he)

end ST.Deal
