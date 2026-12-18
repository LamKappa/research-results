import RP.Receipt.Pure
namespace Rates
open Relay (Unit mix mixMono mixLeft mixRight mixSelf mixMin mixMax mixExist)
namespace Window

variable {w : Window} {s f x : ℚ} {q : Response} {o : Option Plan}

variable (hb : w.inBox s f)
include hb

theorem inBox.ord (m n : ℕ) :
    (w.atPoint s f).ordinary m n ≤ w.ordinary m n :=
  add_le_add (mul_le_mul_of_nonneg_left (Mmono hb.D_le) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (Pmono hb.D_le) (Nat.cast_nonneg _))

theorem inBox.ask (m n : ℕ) : (w.atPoint s f).ask m n ≤ w.ask m n := by
  have ho := hb.ord m n
  have h₁ : (w.atPoint s f).first m n ≤ w.first m n :=
    sub_le_sub ho (gincome hb.1 _)
  have h₂ : (w.atPoint s f).second m n ≤ w.second m n := by
    apply sub_le_sub _ (gincome hb.1 _)
    refine add_le_add (add_le_add ho le_rfl) ?_
    split
    · exact Umono hb.D_le
    exact le_rfl
  have h₃ : (w.atPoint s f).third m n ≤ w.third m n :=
    sub_le_sub (add_le_add (add_le_add ho le_rfl) (Rmono hb.D_le)) (gincome hb.1 _)
  simp only [Window.ask,show (w.atPoint s f).pr=w.pr from rfl]
  split
  · exact max_le_max (max_le_max h₁ h₂) h₃
  split
  · exact max_le_max (max_le_max h₁ h₂)
      (sub_le_sub (add_le_add (add_le_add (hb.ord (m-1) n) le_rfl) (Rmono hb.D_le))
        (gincome hb.1 _))
  exact max_le_max h₁ h₂

theorem inBox.weak (m : ℕ) : (w.atPoint s f).weak m ≤ w.weak m := by
  have h₁ : (if m=1 then U (w.atPoint s f).D else 0) ≤ (if m=1 then U w.D else 0) := by
    split
    · exact Umono hb.D_le
    exact le_rfl
  have ha := max_le_max (le_refl (0:ℚ))
    (sub_le_sub (add_le_add (le_refl (due m)) h₁) (gincome hb.1 b₀))
  simp only [Window.weak]
  split
  next h =>
    simp only [ite_eq_left h] at ha
    exact max_le_max ha (sub_le_sub (add_le_add le_rfl (Rmono hb.D_le))
      (gincome hb.1 _))
  next h =>
    simp only [ite_eq_right h] at ha
    exact ha

theorem inBox.shifted (m : ℕ) : (w.atPoint s f).shifted m ≤ w.shifted m := by
  apply sub_le_sub _ (gincome hb.1 _)
  apply add_le_add _ le_rfl
  refine add_le_add (mul_le_mul_of_nonneg_left (Mmono hb.D_le) (Nat.cast_nonneg m)) ?_
  split
  · exact add_le_add (mul_le_mul_of_nonneg_left (Pmono hb.D_le) (Nat.cast_nonneg _))
      (Umono hb.D_le)
  exact le_rfl

variable (hr : w.range q)
include hr

theorem inBox.back : w.back q ≤ (w.atPoint s f).back q :=
  sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hb.2.1 hr.1))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.2.2.2 Jpos.le) hr.2.2.2.2.1)
theorem inBox.two (b : ℚ) : w.paysTwo q b ≤ (w.atPoint s f).paysTwo q b :=
  add_le_add (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hb.2.1 hr.1))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hb.2.2.2) hr.2.2.2.2.1)) Jpos.le)
theorem inBox.three (m : ℕ) : w.paysThree q m ≤ (w.atPoint s f).paysThree q m :=
  add_le_add (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hb.2.1 hr.1)) le_rfl

theorem inBox.mixed (ht : w.mixed q) : (w.atPoint s f).mixed q := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ht
  have h := hb.back hr
  refine ⟨(Mmono hb.D_le).trans (h₀.trans h),?_,?_,?_⟩
  · exact fun m hm n hn => (hb.ask m n).trans
      ((h₁ m hm n hn).trans (min_le_min (hb.two hr _) h))
  · exact fun hp m hm => (hb.weak m).trans
      ((h₂ hp m hm).trans (min_le_min (hb.two hr _) h))
  exact fun m hm => (max_le_max (hb.ord m (3-m)) (hb.shifted m)).trans
    ((h₃ m hm).trans (hb.three hr _))

omit hr in
theorem inBox.applies (hx : Unit x) (hf : Unit f) (h : w.applies x q o) :
    (w.atPoint s f).applies x q o :=
  ⟨h.1,hb.cash hx h.1 h.2.1,hb.pure hx h.1 hf h.2.2.1,hb.mixed h.1 h.2.2.2⟩
end Window
end Rates
