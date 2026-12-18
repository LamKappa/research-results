import RP.Relay.SmallerBills

namespace Relay.Box
open Reply
variable {v w : Box} {q : Reply} {e x y : ℚ} {l : Segment}
   {m : Method} {o o' : Bool}

theorem onLine_inside (hc : w.onLine e q l) {u : ℚ} (ha : max 1 l.a ≤ u)
    (hb : u ≤ min w.d l.c) : w.growth e q u (l.atX u) := by
  obtain ⟨hl,hr⟩ := hc (ha.trans hb)
  obtain ⟨t,ht,rfl⟩ := mixExist ha hb
  unfold growth at hl hr ⊢
  have hm := mixRight ht hl hr
  simp only [Segment.atX,mix,div_eq_mul_inv] at hm ⊢
  linarith only [hm]

theorem Sub.line (i : Sub v w) (hq : q.ok) (hc : w.onLine e q l) :
    v.onLine e q l := by
  intro hu
  have one (u : ℚ) (ha : max 1 l.a ≤ u) (hb : u ≤ min v.d l.c) :
      v.growth e q u (l.atX u) := by
    have hn : u ≤ 2 := (hb.trans (min_le_left ..)).trans i.inner.2.2.2.2.2.1
    have hp := mul_le_mul_of_nonneg_left i.later (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) hpos.le) (sub_nonneg.mpr hn))
    have hr := onLine_inside hc ha (hb.trans (min_le_min i.d le_rfl))
    unfold growth at hr ⊢
    linarith only [hp,hr,i.floor hq]
  exact ⟨one _ le_rfl hu,one _ hu le_rfl⟩

theorem Sub.extra (i : Sub v w)
    (hq : q.ok) (hc : w.extra m e q) (hflag : w.pr = false → m = .basic) :
    v.extra m e q := by
  cases m with
  | basic => simp only [Box.extra,i.pflag]; exact hc
  | thin =>
    simp only [Box.extra,decide_eq_true_eq] at hc ⊢
    exact ⟨hc.1.trans (i.sing hq),hc.2.trans (add_le_add (i.dbl hq) le_rfl)⟩
  | flat =>
    have he : w.pr := by
      cases hw : w.pr with
      | false => cases hflag hw
      | true => rfl
    simp only [Box.extra,decide_eq_true_eq] at hc ⊢
    exact (i.flat he).trans (hc.trans (i.floor hq))
  | slope =>
    simp only [Box.extra,List.all_eq_true,decide_eq_true_eq] at hc ⊢
    exact fun t ht => i.line hq (hc t ht)

theorem Sub.reduce (i : Sub v w) (ht : w.test m o e q)
    (hf : w.pr = false → m = .basic)
    (ho : o' = decide (v.eu ≤ v.a-e)) : v.test m o' e q := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht ⊢
  have hq := ht.1.1.1
  exact ⟨⟨i.base ho ht.1.1,i.extra hq ht.1.2 hf⟩,i.mixed hq ht.2⟩

end Relay.Box

