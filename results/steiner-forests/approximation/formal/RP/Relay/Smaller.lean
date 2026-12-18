import RP.Relay.Between

namespace Relay
open Reply
theorem exposure_bound (s : ℚ) : 0 ≤ exposure s ∧ exposure s ≤ p :=
  ⟨le_min ppos.le (le_max_left ..),min_le_left ..⟩

theorem exposure_inc : Monotone exposure := by
  intro s t hst
  apply min_le_min le_rfl
  apply max_le_max le_rfl
  exact div_le_div_of_nonneg_right (by linarith only [hst]) (by norm_num [h,Q])

theorem expiry_dec {x y : ℚ} (hx : 0 < x) (hxy : x ≤ y) :
    expiry y ≤ expiry x := by
  unfold expiry
  linarith only [div_le_div_of_nonneg_left (show (0:ℚ) ≤ 2 by norm_num) hx hxy]

namespace Box

structure Sub (v w : Box) : Prop where
  legal : w.legal
  inner : v.legal
  pflag : v.pr = w.pr
  a : w.a ≤ v.a
  b : v.b ≤ w.b
  c : w.c ≤ v.c
  d : v.d ≤ w.d

variable {v w : Box} {q : Reply} {x y e : ℚ} {o o' : Bool}

theorem Sub.earlier (i : Sub v w) : w.el ≤ v.el := exposure_inc i.a
theorem Sub.later (i : Sub v w) : v.eu ≤ w.eu := exposure_inc i.b
theorem Sub.f (i : Sub v w) : v.f ≤ w.f := by
  by_cases hp : w.pr = true
  · have hh := i.legal.2.2.2.2.2.2
    simp only [hp,ite_true] at hh
    simp only [Box.f,i.pflag,hp,ite_true]
    exact expiry_dec (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) hh) i.c
  · simp [Box.f,i.pflag,hp]

theorem Sub.money (i : Sub v w) : w.money ≤ v.money := by
  simp only [Box.money,i.pflag]
  split
  · exact max_le_max le_rfl (by
      linarith only [i.a,mul_le_mul_of_nonneg_left i.f ppos.le])
  · exact le_rfl

theorem Sub.standard (i : Sub v w) (e : ℚ) : v.standard e ≤ w.standard e := by
  unfold Box.standard
  have hc : 0 ≤ v.d := i.inner.2.2.2.1.trans i.inner.2.2.2.2.1
  have he : L-h*(v.el+e) ≤ L-h*(w.el+e) := by
    linarith only [mul_le_mul_of_nonneg_left i.earlier hpos.le]
  have hn := mul_le_mul (min_le_min i.d (le_refl (1:ℚ))) (max_le_max (le_refl (0:ℚ)) he)
      (le_max_left ..) (le_min (hc.trans i.d) zero_le_one)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left i.later
    (mul_nonneg (by norm_num) hpos.le))) hn

theorem Sub.sing (i : Sub v w) (hq : q.ok) : w.sing q ≤ v.sing q := by
  unfold Box.sing
  linarith only [i.a,mul_nonneg (sub_nonneg.mpr hq.2.1) (sub_nonneg.mpr i.a)]

theorem Sub.dbl (i : Sub v w) (hq : q.ok) : w.dbl q ≤ v.dbl q :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left i.a (sub_nonneg.mpr hq.2.1))

theorem Sub.floor (i : Sub v w) (hq : q.ok) : w.floor q ≤ v.floor q :=
  min_le_min (i.sing hq) (i.dbl hq)

theorem Sub.flat (i : Sub v w) (hp : w.pr) : v.flat ≤ w.flat := by
  have hu := i.legal.2.2.2.2.2.2
  simp only [hp,ite_true] at hu
  have hd : 0 < v.d := lt_of_lt_of_le (by norm_num : (0:ℚ)<1)
      ((hu.trans i.c).trans i.inner.2.2.2.2.1)
  have h₁ : 0 ≤ 2*A-k := by norm_num [A,k,z]
  have h₂ : 0 ≤ 2-w.d := sub_nonneg.mpr i.legal.2.2.2.2.2.1
  have h₃ : (2*A-k)*(2-w.d)/w.d ≤ (2*A-k)*(2-v.d)/v.d :=
    (div_le_div_of_nonneg_left (mul_nonneg h₁ h₂) hd i.d).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show 2-w.d ≤ 2-v.d by linarith only [i.d]) h₁) hd.le)
  unfold Box.flat
  linarith only [h₃]

theorem Sub.grant (i : Sub v w)
    (hh : o = true → w.eu ≤ w.a-e) (hv : o' = decide (v.eu ≤ v.a-e)) :
    0 ≤ w.grant o e ∧ w.grant o e ≤ v.grant o' e := by
  have h₁ : 0 ≤ w.eu := (exposure_bound _).1
  have h₂ : 0 ≤ v.eu := (exposure_bound _).1
  simp only [Box.grant,hv,decide_eq_true_eq]
  by_cases ht : o = true
  · have ht' : v.eu ≤ v.a-e := by linarith only [i.a,i.later,hh ht]
    rw [ite_eq_left ht,ite_eq_left ht']
    exact ⟨h₁.trans (hh ht), by linarith only [i.a]⟩
  · rw [ite_eq_right ht]
    split
    · next h => exact ⟨le_refl _,h₂.trans h⟩
    · exact ⟨le_refl _,le_refl _⟩

theorem Sub.base (i : Sub v w)
    (ho : o' = decide (v.eu ≤ v.a-e)) (hb : w.base o e q) : v.base o' e q := by
  obtain ⟨hq,h1,h2,h3,h4,h5,h6,h7⟩ := hb
  have hqv := hq.1
  have hql := hq.2.2.1
  have hbq := mul_le_mul_of_nonneg_right i.b hqv
  have hsl : w.slot ≤ v.slot := by
    unfold slot
    linarith only [mul_le_mul_of_nonneg_left i.c Qpos.le]
  obtain ⟨hg,hh⟩ := i.grant h1 ho
  refine ⟨hq,by rw [ho]; exact of_decide_eq_true,?_,?_,?_,
    (i.standard e).trans (h5.trans (i.floor hq)),?_,?_⟩
  · have hn : p-v.money ≤ p-w.money := by linarith only [i.money]
    linarith only [h2,hbq,mul_le_mul_of_nonneg_left i.earlier Qpos.le,
      mul_le_mul_of_nonneg_left (max_le_max (le_refl 0) hn) hql]
  · linarith only [h3,hbq,mul_le_mul hsl hh hg (slot_nn i.inner),
      mul_le_mul_of_nonneg_left i.money hql]
  · linarith only [h4,hbq,mul_le_mul hsl (min_le_min hh (le_refl p))
        (le_min hg ppos.le) (slot_nn i.inner),
      mul_le_mul_of_nonneg_left (min_le_min i.money (le_refl p)) hql]
  · linarith only [h6,i.sing hq,mul_le_mul_of_nonneg_left i.b ωpos.le]
  · linarith only [h7,i.dbl hq,mul_le_mul_of_nonneg_left i.b ωpos.le]

end Box
end Relay

