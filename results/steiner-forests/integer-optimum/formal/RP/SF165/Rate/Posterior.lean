import RP.SF165.Rate.Signal

namespace R65.Rate
open Cfg Finset
variable {p q : ℚ} {miss : Bool}

def PostOK (X : Three Coord) :=
  (∀ ij ∈ checks, (X ij.1,X ij.2) ∈ postPairs) ∧
  ∀ i, (X i).1 ≤ (X i).2 ∧ (X i).2 ≤ 4
instance (X : Three Coord) : Decidable (PostOK X) := by
  have a : Decidable (∀ ij ∈ checks, (X ij.1,X ij.2) ∈ postPairs) := by infer_instance
  have b : Decidable (∀ i, (X i).1 ≤ (X i).2 ∧ (X i).2 ≤ 4) := by infer_instance
  unfold PostOK
  exact instDecidableAnd

theorem post_ok (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    PostOK (postTri p q) := by
  have all : ∀ i j : Fin 4, ∀ upper : Bool, i.val ≤ j.val → (i.val = j.val → upper = true) →
      PostOK (posteriorTri i.val j.val upper) := by decide +kernel
  exact all ⟨segment p,(segment_ok hp (hpq.trans hq)).1⟩
    ⟨segment q,(segment_ok (hp.trans hpq) hq).1⟩ _
    (segment_mono hpq) (fun he => decide_eq_true (fraction_mono hp (hpq.trans hq) hpq he))

theorem signal_lookup (miss : Bool) (i j : ℕ) (h : i ≤ j) (hj : j ≤ 4) :
    let g := signal miss (index i j)
    g.allow = (if miss then 0 else fee i) ∧ g.hazard = fee j ∧
    g.sendB = (i != 0) ∧ g.notify = (j != 0) := by
  have all : ∀ m : Bool, ∀ i j : Fin 5, i.val ≤ j.val →
      let g := signal m (index i.val j.val)
      g.allow = (if m then 0 else fee i.val) ∧ g.hazard = fee j.val ∧
      g.sendB = (i.val != 0) ∧ g.notify = (j.val != 0) := by decide +kernel
  exact all miss ⟨i,by omega⟩ ⟨j,by omega⟩ h

theorem postW_ok (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : (postW p q).Good := by
  obtain ⟨h₁,h₂⟩ := fraction_ok hp (hpq.trans hq)
  obtain ⟨h₃,h₄⟩ := fraction_ok (hp.trans hpq) hq
  exact (unit_ok h₁ h₂ h₃ h₄).1

theorem avg_post (p q : ℚ) (h : ℕ → ℚ) :
    (postW p q).avg (fun i => h (postTri p q i).1) = interpolate h p ∧
    (postW p q).avg (fun i => h (postTri p q i).2) = interpolate h q := by
  by_cases e : fraction p ≤ fraction q <;>
    simp [postW,postTri,posteriorTri,unitW,W3.avg,interpolate,e] <;>
    constructor <;> ring

theorem prob_sum (p q : ℚ) (g : Index → ℚ) :
    (∑ j, prob p q j * g j) = (postW p q).avg (fun i => g (postIndex p q i)) := by
  simp only [prob,W3.avg,add_mul,mul_assoc,sum_add_distrib,← mul_sum,ite_mul,
    one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem prob_dist (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (∀ j, 0 ≤ prob p q j) ∧ (∑ j, prob p q j) = 1 := by
  have hm := postW_ok hp hpq hq
  constructor
  · intro j
    apply W3.le_avg hm
    intro i
    split <;> norm_num
  simpa using (prob_sum p q (fun _ => 1)).trans (W3.avg_const hm 1)

theorem prob_signals (miss : Bool) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (∑ j, prob p q j * (signal miss j).allow) = (if miss then 0 else offer p) ∧
    (∑ j, prob p q j * (signal miss j).hazard) = offer q ∧
    (∑ j, prob p q j * bit (signal miss j).sendB) = ramp p ∧
    (∑ j, prob p q j * bit (signal miss j).notify) = ramp q := by
  have hg := (post_ok hp hpq hq).2
  have hh (i) := signal_lookup miss _ _ (hg i).1 (hg i).2
  simp only [prob_sum,postIndex,fun i => (hh i).1,fun i => (hh i).2.1,
    fun i => (hh i).2.2.1, fun i => (hh i).2.2.2, W3.avg_ite,
    W3.avg_const (postW_ok hp hpq hq), (avg_post p q fee).1,(avg_post p q fee).2,offer,true_and]
  exact ⟨(avg_post p q (fun i => bit (i != 0))).1,
    (avg_post p q (fun i => bit (i != 0))).2⟩

theorem avg_vote {p q : ℚ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (b : Body) :
    (postW p q).avg (fun i => voteAt (postTri p q i) b) = vote p q b := by
  simp only [voteAt,vote,W3.avg_add,W3.avg_mul',W3.avg_sub,W3.avg_const (postW_ok hp hpq hq),
    (avg_post p q knot).1,(avg_post p q knot).2,knot_identity hp (hpq.trans hq),
    knot_identity (hp.trans hpq) hq]

set_option maxHeartbeats 1200000 in
theorem posterior_vote {B : Index → Body} (hb : Votes B)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    -σ ≤ ∑ j, prob p q j * vote p q (B j) := by
  have hm := postW_ok hp hpq hq
  have test (ij) (hij : ij ∈ checks) :
      2*(-σ) ≤ voteAt (postTri p q ij.1) (B (postIndex p q ij.2)) +
        voteAt (postTri p q ij.2) (B (postIndex p q ij.1)) :=
    hb (postTri p q ij.1,postTri p q ij.2) ((post_ok hp hpq hq).1 ij hij)
  have cross := W3.polar hm (x := -σ)
    (h := fun i j => voteAt (postTri p q i) (B (postIndex p q j)))
    test
  rw [prob_sum]
  exact cross.trans_eq ((W3.avg_swap (postW p q)
    (fun i j => voteAt (postTri p q i) (B (postIndex p q j)))).trans
    (congrArg (postW p q).avg (funext fun j => avg_vote hp hpq hq (B (postIndex p q j)))))

variable {k : Kind} {s f : ℚ}

theorem Profile.posterior (P : Profile k s f miss) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (∀ j, 0 ≤ prob p q j) ∧ (∑ j, prob p q j) = 1 ∧
    (∑ j, prob p q j * (P.act j).allow) = (if miss then 0 else offer p) ∧
    (∑ j, prob p q j * (P.act j).hazard) = offer q ∧
    (∑ j, prob p q j * bit (P.act j).sendB) = ramp p ∧
    (∑ j, prob p q j * bit (P.act j).notify) = ramp q ∧
    -σ ≤ ∑ j, prob p q j * (p*(P.act j).K + (1-q)*(P.act j).D + (q-p)*(P.act j).N) := by
  obtain ⟨a,b⟩ := prob_dist hp hpq hq
  obtain ⟨c,d,e,g⟩ := prob_signals miss hp hpq hq
  exact ⟨a,b,c,d,e,g,posterior_vote P.votes hp hpq hq⟩

end R65.Rate
