import DD.Weave.Wallet
import DD.Weave.Gear
namespace DD.Weave
open Price Budget Twig Early Tile Tile.Kind KSum
noncomputable section

namespace Slot
variable {r : Role}

theorem bounds (h : r.banded) : 14 ≤ r.slot ∧ r.slot < r.ty.last := by
  simpa only [Role.banded,Bool.and_eq_true,decide_eq_true_eq] using h

theorem guard (h : r.banded) :
    r.need ∧ ¬ r.half ∧ ¬r.delay ∧ ¬r.shut ∧ ¬r.third ∧ r.factor = 0 := by
  obtain ⟨u,v⟩ := bounds h
  have d : ¬r.delay := by simp [Role.delay,Role.wide,Role.mid,Role.spare];omega
  have t : ¬r.shut := by simp [Role.shut];omega
  have x : ¬r.fullCost := by
    simp [Role.fullCost,Role.shut];omega
  refine ⟨?_,?_,d,t,?_,?_⟩
  · simp [Role.need];omega
  · simp [Role.half,d,t];omega
  · simp [Role.third];omega
  · simp [Role.factor,x,d]

theorem high (h : r.hi) :
    r.ty = N ∧ ¬r.lo ∧ r.banded ∧ ¬r.relay ∧ r.rate = ce := by
  have p := (Bool.and_eq_true ..).mp h
  have a := beq_iff_eq.mp p.1
  have q : ¬r.lo := by simp [Role.lo,a]
  have m := guard p.2
  have k : ¬r.relay := by
    have s := (bounds p.2).1
    simp [Role.relay,m.2.1,q];omega
  exact ⟨a,q,p.2,k,by rw [Role.rate];simp [m.1,h]⟩

theorem lower (h : r.lo) :
    r.ty = Z ∧ ¬r.hi ∧ r.banded ∧ r.relay ∧ r.share = 1 ∧
    r.rate = cd+ce*r.quota/2 := by
  have p := (Bool.and_eq_true ..).mp h
  have a := beq_iff_eq.mp p.1
  have q : ¬r.hi := by simp [Role.hi,a]
  have m := guard p.2
  exact ⟨a,q,p.2,by simp [Role.relay,h],by simp [Role.share,m.2.1],
    by simp [Role.rate,m.1,q,h]⟩

theorem scale_eq (a : Role) :
    ((cd+ce*a.age/2:ℚ):ℝ) = δ+Price.e*(if a.relay then (a.share:ℝ) else 0) := by
  have q1 : (cd:ℝ) = δ := change_units.2.2.2.2.2.2.2.2.1
  have q2 : (ce:ℝ) = e := change_units.2.2.2.2.2.2.2.2.2.2.1
  have g : (a.age:ℝ)/2 = if a.relay then (a.share:ℝ) else 0 := by
    unfold Role.age Role.share
    split_ifs <;> norm_num
  push_cast;rw [q1,q2,←g];ring

theorem rate_pull (z : r.lo) (a : Role) (e : r.quota = a.age) :
    (r.rate:ℝ) = δ+Price.e*(if a.relay then (a.share:ℝ) else 0) := by
  rw [(lower z).2.2.2.2.2,e,scale_eq]

theorem inactive_meter {V : Type} (b : BTree V) (w) (h : r.banded) :
    pulse r b w = 0 := by
  obtain ⟨_,_,_,_,u,p⟩ := guard h
  simp [pulse,u,p]

theorem low_balance {V ι : Type} [DecidableEq V] (A : World V ι) (b : BTree V) (w)
    (h : r.lo) : held A r b w = Late.bulk A b (Late.next b) ∧ entered r b w = 0 := by
  obtain ⟨_,u,_,v,q,_⟩ := lower h
  simp [held,u,v,q,h,entered]

theorem cap_rate (a : Role) :
    (0:ℝ) ≤ a.share ∧ (a.share:ℝ) ≤ 1 := by rw [Role.share];split <;> norm_num
theorem unit_rate (a : Role) (w : ¬a.half) : (a.share:ℝ) = 1 := by
  rw [Role.share,ite_eq_right w];norm_num

theorem put_rate {r : Role} (h : r.rate ≠ 0) : r.need = true := by
  by_contra v; exact h (ite_eq_left (by simpa using v))

theorem rate_max (a : Role) :
    (0:ℝ) ≤ a.rate ∧ (a.rate:ℝ) ≤ Price.D := by
  by_cases n : ¬a.need
  · norm_num [Role.rate,n,D,δ,e,δ₃,s]
  have kn : a.need := not_not.mp n
  by_cases h : a.hi
  · rw [(high h).2.2.2.2]
    norm_num [ce,cd,cd3,cs,D,e,δ,δ₃,s]
  by_cases l : a.lo
  · have u := lower l
    have q : a.quota ≤ 2 := by
      have b := (bounds u.2.2.1).2
      rw [u.1] at b
      change a.slot < 32 at b
      rw [Role.quota,ite_eq_left l];omega
    have k : a.quota=0 ∨ a.quota=1 ∨ a.quota=2 := by omega
    rw [u.2.2.2.2.2]
    rcases k with z|z|z <;> rw [z] <;> norm_num [ce,cd,cd3,cs,D,e,δ,δ₃,s]
  rw [Role.rate,ite_eq_right (by simp [kn]),ite_eq_right h,ite_eq_right l]
  rw [Role.share];split <;> norm_num [cD,ce,cd,cd3,cs,D,e,δ,δ₃,s]

end Slot
end
end DD.Weave
