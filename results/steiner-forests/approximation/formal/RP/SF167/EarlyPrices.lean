import RP.SF167.ConvexPlans
namespace R67.Price
noncomputable section

variable {W : Box} {s f v g l h l' h' : ℚ} {k : Kind} {j : State}
    {sh qa qb : Bool} {t : Base} {z : Action}
theorem Qpos : 0 < Q := by norm_num [Q,grid]
theorem Action.credit (ha : z.range k j) : 0 ≤ z.v := ha.1.trans ha.2.1

theorem shift_income (hs : s ≤ h) (ha : z.range k j) :
    (r-h)*z.v+alert k h ≤ (r-s)*z.v+alert k s := by
  by_cases he : k = .alerted
  · rw [he,ha.2.2.2.2.2.1 he]
    simp [alert];linarith
  simp only [alert,beq_iff_eq,he,ite_false,add_zero]
  exact mul_le_mul_of_nonneg_right (by linarith) (Action.credit ha)

theorem slot_prices (hl : l ≤ s) (hf : f ≤ h) :
    fee k j t s qa ≤ fee k j t l qa ∧
    through k j l qa ≤ through k j s qa ∧
    detour k j l qa ≤ detour k j s qa ∧
    third k j l qa ≤ third k j s qa ∧
    0 ≤ support k j l h ∧ support k j l h ≤ support k j s f := by
  have he := mul_le_mul_of_nonneg_left hl Qpos.le
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold fee
    split_ifs <;> first | exact le_rfl | linarith only [he] |
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) Qpos.le
  · unfold through
    split_ifs <;> first | exact le_rfl | exact he
  · unfold detour
    split_ifs <;> first | exact le_rfl | exact he |
      exact mul_le_mul_of_nonneg_left (min_le_min hl le_rfl) Qpos.le
  · unfold third
    split_ifs <;> first | exact le_rfl | exact he
  · unfold support;split
    · exact le_max_left ..
    exact le_rfl
  · unfold support;split
    · exact max_le_max le_rfl (by linarith)
    exact le_rfl

theorem shifted_tax (t : Base) (j : State) (hf : f ≤ h) :
    t.pay j f ≤ t.pay j h ∧ t.grant j f ≤ t.grant j h := by
  have hc : t.charge j f ≤ t.charge j h := by
    unfold Base.charge
    split
    · exact mul_le_mul_of_nonneg_left hf (by norm_num [μ,floorV,grid])
    exact le_rfl
  exact ⟨add_le_add_right hc _,add_le_add_right hc _⟩

theorem early_inside {u v' : ℚ} (hi : W.In s f) (ha : z.range W.kind j)
    (hd : early W.kind j t z.v W.low W.high W.f1 sh qa qb u v') :
    early W.kind j t z.v s s f sh qa qb u v' := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hd
  obtain ⟨hf,ht,hb,hn,hnn,hx⟩ := slot_prices (k:=W.kind) (j:=j) (qa:=qa) (t:=t) hi.1 hi.2.2.2
  have hp := (shifted_tax t j hi.2.2.2).1
  have hs := mul_le_mul_of_nonneg_right hi.2.1 (Action.credit ha)
  have hl := mul_le_mul_of_nonneg_right hx h0.1
  have hz := mul_le_mul_of_nonneg_right hi.2.2.2 h0.2.1
  have ha' := shift_income hi.2.1 ha
  refine ⟨⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,
    fun he => h0.2.2.2.2.1 (le_antisymm (hx.trans_eq he) hnn),h0.2.2.2.2.2⟩,?_,?_,?_,?_⟩
  · cases qb <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h1 ⊢ <;>
      linarith only [ha',hp,hz,hf,h1,hl]
  · cases qb <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h2 ⊢ <;>
      linarith only [hp,hz,ht,h2,hl,hs]
  · cases qb <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h3 ⊢ <;>
      linarith only [hp,hz,hb,h3,hl,hs]
  · cases qb <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h4 ⊢ <;>
      linarith only [hp,hz,hn,h4,hl,hs]

theorem early_all (hi : W.In s f) (ha : z.range W.kind j)
    (hd : earlyBox W j t z) (sh qa qb : Bool) :
    early W.kind j t z.v s s f sh qa qb
      (z.lengths sh qa qb).1 (z.lengths sh qa qb).2 :=
  early_inside hi ha (hd sh (by cases sh <;> simp) qa
    (by cases qa <;> simp) qb (by cases qb <;> simp))

end
end R67.Price
