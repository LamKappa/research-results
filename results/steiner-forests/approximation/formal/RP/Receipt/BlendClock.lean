import RP.Receipt.Blend
namespace Rates
open Relay (Unit mix mixMono mixLeft mixRight mixSelf mixMin mixMax mixExist)
namespace Window
variable {a x y : ℚ} {w : Window} {q r : Response} {o : Option Plan} {t : Plan}


theorem blend_minus (w : Window) (a x y A B : ℚ) :
    A-B*w.e (mix a x y)=mix a (A-B*w.e x) (A-B*w.e y) := by
  rw [blend_e];unfold mix;ring

theorem blend_pays (ha : Unit a) (hq : w.pays x q t) (hr : w.pays y r t) :
    w.pays (mix a x y) (blend a q r) t := by
  unfold pays
  rw [blend_minus]
  exact ⟨(mixMono ha hq.1 hr.1).trans (blend_I _ ha _ _),
    (mixLeft ha hq.2 hr.2).trans (blend_I _ ha _ _)⟩

theorem blend_common (ha : Unit a) (hq : w.common x q) (hr : w.common y r) :
    w.common (mix a x y) (blend a q r) := by
  obtain ⟨q1,q2,q3,q4⟩ := hq
  obtain ⟨r1,r2,r3,r4⟩ := hr
  have hi := w.blend_I ha q r
  refine ⟨(mixLeft ha q1 r1).trans hi,(mixLeft ha q2 r2).trans hi,?_,
    fun j h => blend_pays ha (q4 j h) (r4 j h)⟩
  rw [blend_minus]
  exact (mixMono ha q3 r3).trans hi

theorem blend_thin (w : Window) (a x y : ℚ) :
    w.thin (mix a x y)=mix a (w.thin x) (w.thin y) :=
  blend_minus ..
theorem blend_line (w : Window) (a x y f : ℚ) :
    w.line (mix a x y) f=mix a (w.line x f) (w.line y f) := by
  unfold line
  rw [blend_thin]
  unfold mix
  ring
theorem blend_early (ha : Unit a) (hq : w.early x q) (hr : w.early y r) :
    w.early (mix a x y) (blend a q r) := by
  obtain ⟨q1,q2⟩ := hq
  obtain ⟨r1,r2⟩ := hr
  have hi := w.blend_I' ha q r
  refine ⟨(mixLeft ha q1 r1).trans hi,?_⟩
  by_cases he : w.pr=true
  · rw [ite_eq_left he] at q2 r2 ⊢
    rw [blend_line,blend_line]
    exact ⟨(mixMono ha q2.1 r2.1).trans hi,(mixMono ha q2.2 r2.2).trans hi⟩
  rw [ite_eq_right he] at q2 r2 ⊢
  rw [blend_thin]
  exact ⟨(mixMono ha q2.1 r2.1).trans hi,(mixLeft ha q2.2 r2.2).trans hi⟩

theorem blend_clock (ha : Unit a) (hq : w.clock x q o) (hr : w.clock y r o) :
    w.clock (mix a x y) (blend a q r) o := by
  cases o with
  | none =>
    simp only [clock] at hq hr ⊢
    rw [blend_H,blend_B]
    refine ⟨hq.1,hq.2.1,mixLeft ha hq.2.2.1 hr.2.2.1,?_⟩
    have hh := mixLeft ha hq.2.2.2 hr.2.2.2
    unfold mix at *
    linarith only [hh]
  | some t =>
    simp only [clock] at hq hr ⊢
    rw [blend_minus]
    exact (mixMono ha hq hr).trans (w.blend_I ha q r)

theorem blend_pure (ha : Unit a) (hq : w.pure x q o) (hr : w.pure y r o) :
    w.pure (mix a x y) (blend a q r) o :=
  fun hs => ⟨blend_common ha (hq hs).1 (hr hs).1,blend_early ha (hq hs).2.1 (hr hs).2.1,
    blend_clock ha (hq hs).2.2 (hr hs).2.2⟩

end Window
end Rates
