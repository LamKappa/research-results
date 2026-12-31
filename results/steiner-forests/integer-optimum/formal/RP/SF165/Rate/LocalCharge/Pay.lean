import RP.SF165.Rate.LocalCharge.Panel

/-! Actual occurrence prices with the original priority order of
exceptions, cancellations, inner awards and truth tests. -/
namespace R65.Rate.LocalCharge
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (otherBasic realUse)
open R67.Guard (clip)
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {Y : ℚ} {T : Finset (Era V E)} {r : Era V E} {o o' o'' : Occ V E}
    {U U' U'' J : Finset V} {i j k : Mask D} {d : D}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}
    {z : Mask D → Rate.Action} {c : Ledger.Card D} {R : Finset D}
    {A : Finset (Finset V)}


theorem root_paid (he : letter g o=finalMask g P F T J) :
    amount a R L s₀ z J c o = finalRate a z J := by
  rw [amount,offerAt,ite_eq_left he]

namespace Entry
variable (u : Entry a J i o)
include u

theorem outside (hx : ¬ exceptions g P F h T L J i) (hn : ¬ c.inside (clip R i)) :
    amount a R L s₀ z J c o =
      stipend a R L s₀ z J c i (Era.weight g F o=1)+luck a R s₀ z J c o := by
  rw [amount,(mem_times.mp u.atTime).2,offerAt,ite_eq_right (mem_erase.mp u.basic).1,
    ite_eq_right hx,ite_eq_right u.ordinary,ite_eq_right hn]

theorem inside (hx : ¬ exceptions g P F h T L J i) (hn : c.inside (clip R i)) :
    amount a R L s₀ z J c o = (stage a z J).half := by
  rw [amount,(mem_times.mp u.atTime).2,offerAt,ite_eq_right (mem_erase.mp u.basic).1,
    ite_eq_right hx,ite_eq_right u.ordinary,ite_eq_left hn]

theorem exception (hx : exceptions g P F h T L J i) :
    amount a R L s₀ z J c o = 2 := by
  rw [amount,(mem_times.mp u.atTime).2,offerAt,ite_eq_right (mem_erase.mp u.basic).1,
    ite_eq_left hx]

theorem unrouted (hb : openBill a R L J c i) :
    let P₀ := stage a z J
    amount a R L s₀ z J c o = P₀.half+P₀.J+
      (if reverseB a R L s₀ J c i then P₀.lam else 0)-P₀.rho+luck a R s₀ z J c o := by
  obtain ⟨_,hx,hn,he⟩ := hb
  rw [u.outside hx hn]
  simp only [stipend,ite_eq_left he]

theorem capped (hx : ¬ exceptions g P F h T L J i) (hn : ¬ c.inside (clip R i))
    (ht : a.edgeLabel i) (hc : kind g P h s₀ i = .capOrd) :
    let P₀ := stage a z J
    amount a R L s₀ z J c o = P₀.half+P₀.L+
      (if Era.weight g F o=1 then 0 else P₀.z/2-P₀.rho)+luck a R s₀ z J c o := by
  rw [u.outside hx hn]
  simp only [stipend,ite_eq_right (not_not.mpr ht),ite_eq_left hc]
  by_cases hs : Era.weight g F o=1 <;> simp only [hs,ite_true,ite_false]

theorem payB (hb : routeB a R L s₀ J c i) :
    let P₀ := stage a z J
    let y := earns g P h s₀ z i
    amount a R L s₀ z J c o = (if Era.weight g F o=1 then B1 (s₀ i) y P₀ else B2 y P₀)
      -P₀.rho+luck a R s₀ z J c o := by
  obtain ⟨_,hx,hn,ht,hc⟩ := hb.1
  rw [u.outside hx hn]
  simp only [stipend,ite_eq_right (not_not.mpr ht),ite_eq_right hc,ite_eq_left hb]
  by_cases hs : Era.weight g F o=1 <;> simp only [hs,ite_true,ite_false]

theorem payE (ha : normalAsk a R L s₀ J c i)
    (hb : ¬routeB a R L s₀ J c i) :
    let P₀ := stage a z J
    let y := earns g P h s₀ z i
    amount a R L s₀ z J c o = (if Era.weight g F o=1 then E1 (s₀ i) y P₀ else E2 y P₀)
      -P₀.rho+luck a R s₀ z J c o := by
  obtain ⟨_,hx,hn,ht,hc⟩ := ha
  rw [u.outside hx hn]
  simp only [stipend,ite_eq_right (not_not.mpr ht),ite_eq_right hc,ite_eq_right hb]
  by_cases hs : Era.weight g F o=1 <;> simp only [hs,ite_true,ite_false]

end Entry

end
end R65.Rate.LocalCharge
