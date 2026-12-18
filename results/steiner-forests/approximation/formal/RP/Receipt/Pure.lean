import RP.Receipt.Bounds
namespace Rates
open Relay (Unit mix mixMono mixLeft mixRight mixSelf mixMin mixMax mixExist)
namespace Window

variable {w : Window} {s f x : ℚ} {q : Response} {o : Option Plan}

variable (hb : w.inBox s f) (hx : Unit x) (hr : w.range q)
include hb hx hr

theorem inBox.common (ht : w.common x q) : (w.atPoint s f).common x q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht
  have hd := hb.D_le
  have he := hb.e_le hx
  have hi := hb.I_le hr
  refine ⟨(add_le_add le_rfl (Umono hd)).trans (h₁.trans hi),
    (add_le_add le_rfl (Pmono hd)).trans (h₂.trans hi),?_,?_⟩
  · exact (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd
      (mul_nonneg (by norm_num) hpos.le))) (mul_le_mul_of_nonneg_left he hpos.le)).trans
        (h₃.trans hi)
  intro t hm
  obtain ⟨hl,hl'⟩ := h₄ t hm
  exact ⟨(sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd
    (add_nonneg (mul_nonneg (by norm_num) (apos t)) (bpos t))))
      (mul_le_mul_of_nonneg_left he (apos t))).trans (hl.trans hi),
    (add_le_add le_rfl (charge_mono t hd)).trans (hl'.trans hi)⟩

theorem inBox.early (hf : Unit f) (hh : w.early x q) : (w.atPoint s f).early x q := by
  have hd := hb.D_le
  have he := hb.e_le hx
  have hi := hb.cheap hr
  have h₄ := mul_le_mul_of_nonneg_left hd (mul_nonneg (show (0:ℚ) ≤ 4 by norm_num) γpos.le)
  have h₃ := mul_le_mul_of_nonneg_left hd (mul_nonneg (show (0:ℚ) ≤ 3 by norm_num) γpos.le)
  have hw : (w.atPoint s f).wide ≤ w.wide := add_le_add le_rfl h₄
  have ht : (w.atPoint s f).thin x ≤ w.thin x :=
    sub_le_sub (add_le_add le_rfl h₃) (mul_le_mul_of_nonneg_left he γpos.le)
  refine ⟨hw.trans (hh.1.trans hi),?_⟩
  have hp : (w.atPoint s f).pr=w.pr := rfl
  have ht' := hh.2
  rw [hp]
  split
  next hpr =>
    rw [ite_eq_left hpr] at ht'
    have hlow : (w.atPoint s f).line x f ≤ w.line x f :=
      add_le_add (mul_le_mul_of_nonneg_left ht hf.nn)
        (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hf.le))
    obtain ⟨t,h0,h1⟩ := mixExist hb.2.2.1 hb.2.2.2
    have hm : w.line x f ≤ w.I' q := by
      rw [← h1]
      have heq : w.line x (mix t w.c w.d) = mix t (w.line x w.c) (w.line x w.d) := by
        unfold line mix
        ring
      rw [heq]
      exact mixRight h0 ht'.1 ht'.2
    exact ⟨hlow.trans (hm.trans hi),hlow.trans (hm.trans hi)⟩
  next hpr =>
    rw [ite_eq_right hpr] at ht'
    exact ⟨ht.trans (ht'.1.trans hi),(add_le_add le_rfl h₄).trans (ht'.2.trans hi)⟩

theorem inBox.clock (hc : w.clock x q o) : (w.atPoint s f).clock x q o := by
  cases o with
  | none =>
    have hn : 0 ≤ (w.atPoint s f).D := by
      unfold D
      split
      · exact le_rfl
      exact ononneg _
    exact ⟨hc.1,le_antisymm (hb.D_le.trans_eq hc.2.1) hn,hc.2.2.1.trans (hb.H_le hr),
      hc.2.2.2.trans (add_le_add (hb.B_le hr) le_rfl)⟩
  | some t =>
    exact (sub_le_sub
      (add_le_add (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hb.2.2.1 (cpos t)))
        (mul_le_mul_of_nonneg_left hb.D_le (mul_nonneg (by norm_num) (apos t))))
      (mul_le_mul_of_nonneg_left (hb.e_le hx) (bpos t))).trans (hc.trans (hb.I_le hr))

theorem inBox.pure (hf : Unit f) (ht : w.pure x q o) : (w.atPoint s f).pure x q o :=
  fun ha => ⟨hb.common hx hr (ht ha).1,hb.early hx hr hf (ht ha).2.1,
    hb.clock hx hr (ht ha).2.2⟩
end Window
end Rates
