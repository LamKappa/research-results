import RP.Receipt.BlendClock
namespace Rates
open Relay (Unit mix mixMono mixLeft mixRight mixSelf mixMin mixMax mixExist)
namespace Window
variable {a x y : ℚ} {w : Window} {q r : Response} {o : Option Plan} {t : Plan}


theorem blend_back (w : Window) (a : ℚ) (q r : Response) :
    w.back (blend a q r)=mix a (w.back q) (w.back r) := by
  simp only [back,blend,mix]
  ring
theorem blend_two (w : Window) (a : ℚ) (q r : Response) (b : ℚ) :
    w.paysTwo (blend a q r) b=mix a (w.paysTwo q b) (w.paysTwo r b) := by
  simp only [paysTwo,blend,mix]
  ring
theorem blend_three (w : Window) (a : ℚ) (q r : Response) (m : ℕ) :
    w.paysThree (blend a q r) m=mix a (w.paysThree q m) (w.paysThree r m) := by
  simp only [paysThree,blend,mix]
  ring

theorem blend_le (ha : Unit a) {b l : ℚ}
    (hq : l ≤ min (w.paysTwo q b) (w.back q))
    (hr : l ≤ min (w.paysTwo r b) (w.back r)) :
    l ≤ min (w.paysTwo (blend a q r) b) (w.back (blend a q r)) := by
  rw [blend_back,blend_two]
  rw [le_min_iff] at hq hr
  exact le_min (mixLeft ha hq.1 hr.1) (mixLeft ha hq.2 hr.2)

theorem blend_mixed (ha : Unit a) (hq : w.mixed q) (hr : w.mixed r) :
    w.mixed (blend a q r) := by
  obtain ⟨q1,q2,q3,q4⟩ := hq
  obtain ⟨r1,r2,r3,r4⟩ := hr
  refine ⟨?_,fun m hm n hn => blend_le ha (q2 m hm n hn) (r2 m hm n hn),
    fun hp m hm => blend_le ha (q3 hp m hm) (r3 hp m hm),?_⟩
  · rw [blend_back]
    exact mixLeft ha q1 r1
  intro m hm
  rw [blend_three]
  exact mixLeft ha (q4 _ hm) (r4 _ hm)

theorem blend_applies (ha : Unit a) (hq : w.applies x q o) (hr : w.applies y r o) :
    w.applies (mix a x y) (blend a q r) o :=
  ⟨blend_range ha hq.1 hr.1,blend_cash ha hq.2.1 hr.2.1,
    blend_pure ha hq.2.2.1 hr.2.2.1,blend_mixed ha hq.2.2.2 hr.2.2.2⟩

end Window
end Rates
