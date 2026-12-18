import RP.Relay.Response
import RP.Relay.Properties
namespace Relay

def answer (s x e : ℚ) :=
  if s = J then defaultReply else (respond s x e).2

def fhi : Box := ⟨J,J,1,2,true⟩
def flo : Box := ⟨J,J,0,1,false⟩
theorem fhi_ok : fhi.legal ∧ fhi.mixed defaultReply := by decide +kernel
theorem flo_ok : flo.legal ∧ flo.mixed defaultReply := by decide +kernel

theorem far_all {x e : ℚ} (hx : 0 < x) (hx' : x ≤ 2) (he : 0 ≤ e) :
    ValidReply J x e defaultReply := by
  have hm : (point J x).mixed defaultReply := by
    have hd : defaultReply.ok := by decide +kernel
    rcases lt_or_ge 1 x with h|h
    · exact (pointSub (s:=J) (x:=x) (w:=fhi) ⟨le_rfl,le_rfl,h.le,hx'⟩ fhi_ok.1
        (by simp [fhi,h])).mixed hd fhi_ok.2
    · exact (pointSub (s:=J) (x:=x) (w:=flo) ⟨le_rfl,le_rfl,hx.le,h⟩ flo_ok.1
        (by simp [flo,not_lt.mpr h])).mixed hd flo_ok.2
  apply meets (m:=.thin)
  unfold answers
  simp only [Box.test,Bool.and_eq_true,decide_eq_true_eq]
  have hje : exposure J=p := by decide +kernel
  have he0 : 0 ≤ min J e := le_min Jpos.le he
  have habs : max 0 (L-h*(p+min J e))=0 := by
    apply max_eq_left
    have hh := mul_nonneg hpos.le he0
    have hp : L-h*p ≤ 0 := by decide +kernel
    linarith only [hh,hp]
  refine ⟨⟨?_,?_⟩,hm⟩
  · have ht : 0 ≤ (point J x).grant (enable J (min J e)) (min J e) := by
      rw [point_grant]
      unfold residual
      split
      · next h => exact (exposure_bound _).1.trans h
      · exact le_rfl
    have hsl : 0 ≤ (point J x).slot := div_nonneg
      (mul_nonneg Qpos.le hx.le) (by norm_num)
    refine ⟨by decide +kernel,?_,?_,?_,?_,?_,?_,?_⟩
    · exact of_decide_eq_true
    · simp [Box.el,point,hje,defaultReply]
    · simp only [defaultReply,mul_zero,zero_mul,add_zero,zero_sub]
      exact (neg_nonpos.mpr Wpos.le).trans (mul_nonneg hsl ht)
    · simp only [defaultReply,mul_zero,zero_mul,add_zero,zero_sub]
      exact (neg_nonpos.mpr Wpos.le).trans (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) θpos.le) ppos.le)
        (mul_nonneg hsl (le_min ht ppos.le)))
    · simp only [Box.standard,point,Box.eu,Box.el,hje,habs,mul_zero,add_zero,
        Box.floor,Box.sing,Box.dbl,defaultReply]
      decide +kernel
    · simp only [Box.sing,defaultReply,point]
      decide +kernel
    · simp only [Box.dbl,defaultReply,point]
      decide +kernel
  · simp only [Box.extra,decide_eq_true_eq]
    simp only [Box.sing,Box.dbl,defaultReply,point]
    decide +kernel

theorem certified {s x e : ℚ} (hs : 0 ≤ s) (hs' : s ≤ J) (hx : 0 < x)
    (hx' : x ≤ 2) (he : 0 ≤ e) (he' : e ≤ p*expiry x) :
    ValidReply s x e (answer s x e) := by
  unfold answer
  split
  · next h =>
    subst s
    exact far_all hx hx' he
  · exact meets (all_prices hs hs' hx hx' he he')

end Relay

