import RP.SF165.Rate.Payment

namespace R65.Rate
open Cfg

/-- One price-dependent public family of ten actions. Its construction has no
posterior input. The probability used in the existence proof has no price input. -/
structure Response (k : Kind) (s f : ℚ) (miss : Bool) (p q : ℚ) (z : Index → Action) : Prop where
  paid : ∀ j, Paid k s f miss (z j)
  nonneg : ∀ j, 0 ≤ prob p q j
  total : (∑ j, prob p q j) = 1
  allow : (∑ j, prob p q j * (z j).allow) = if miss then 0 else offer p
  hazard : (∑ j, prob p q j * (z j).hazard) = offer q
  sendB : (∑ j, prob p q j * bit (z j).sendB) = ramp p
  notify : (∑ j, prob p q j * bit (z j).notify) = ramp q
  money : -σ ≤ ∑ j, prob p q j * (p*(z j).K + (1-q)*(z j).D + (q-p)*(z j).N)

variable {s f p q : ℚ} {pr miss : Bool}

theorem Atlas.response (A : Atlas) (hv : Valid (classify pr s) s f) (miss : Bool)
    (hp : 0 ≤ p) (hm : p ≤ q) (hq : q ≤ 1) :
    Response (classify pr s) s f miss p q (A.action pr s f miss) := by
  obtain ⟨u,v,a,b,c,d,e⟩ := (A.profile hv miss).posterior hp hm hq
  exact ⟨A.action_paid hv miss,u,v,a,b,c,d,e⟩

theorem Response.compatible {s' f' p' q' : ℚ} {k k' : Kind} {missing : Bool}
    {z z' : Index → Action} (h : Response k s f miss p q z) (h' : Response k' s' f' missing p' q' z')
    (hp : 0 ≤ p) (harc : p ≤ q') (hq : q' ≤ 1) :
    (∑ j, prob p q j * (z j).allow) ≤ (∑ j, prob p' q' j * (z' j).hazard) ∧
    (∑ j, prob p q j * bit (z j).sendB) ≤ (∑ j, prob p' q' j * bit (z' j).notify) := by
  rw [h.allow,h'.hazard,h.sendB,h'.notify]
  refine ⟨?_,ramp_mono hp harc hq⟩
  split
  · exact endpoints.1.symm.trans_le (offer_mono le_rfl (hp.trans harc) hq)
  exact offer_mono hp harc hq

theorem Response.mean_v {k : Kind} {z : Index → Action}
    (h : Response k s f miss p q z) :
    0 ≤ (∑ j, prob p q j * (z j).vt) ∧
    (∑ j, prob p q j * (z j).vt) ≤ (∑ j, prob p q j * (z j).v) ∧
    (∑ j, prob p q j * (z j).v) ≤ vmax := by
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (h.nonneg j) (h.paid j).range.1,
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h.paid j).range.2.1 (h.nonneg j),?_⟩
  calc
    _ ≤ ∑ j, prob p q j * vmax := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h.paid j).range.2.2.1 (h.nonneg j)
    _ = vmax := by rw [← Finset.sum_mul,h.total,one_mul]

end R65.Rate
