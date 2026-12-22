import RP.SF167.PurePrices
namespace R67.Price
noncomputable section
variable {W : Box} {s f l h u v : ℚ} {k : Kind} {j : State}
    {t : Base} {z : Action} {P : Plan} {E : Envelope} {q : Role}

theorem loss_inside (hd : dominated W E) (hp : Permits q P) (hs : s ≤ W.high) :
    earlyLoss s P ≤ E.premature ∧
    ∀ i (many : Bool), finalLoss s ((doubleShare i many : ℚ)/2) W.kind.preferred P ≤
      E.side (doubleShare i many) := by
  have he := (hd _ _ hp).1
  have hx := mul_le_mul_of_nonneg_right hs hp.shape.2.2.1
  have hy := mul_le_mul_of_nonneg_right hs hp.shape.2.2.2.1
  refine ⟨le_trans ?_ he.1,?_⟩
  · unfold earlyLoss
    linarith only [hx,hy]
  intro i many
  have hb : doubleShare i many ∈ [0,1,2] := by unfold doubleShare;split_ifs <;> simp
  generalize doubleShare i many = u at *
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl
  · norm_num only [Nat.cast_zero,zero_div]
    apply le_trans _ he.2.1
    unfold finalLoss
    split <;> linarith only [hx,hy]
  · norm_num only [Nat.cast_one]
    apply le_trans _ he.2.2.1
    unfold finalLoss
    split <;> linarith only [hx,hy]
  · norm_num only [Nat.cast_ofNat,div_self (by norm_num : (2:ℚ) ≠ 0)]
    apply le_trans _ he.2.2.2
    unfold finalLoss
    linarith only [hx]

theorem credit_nonnegative (pr : Bool) (m e : ℕ) : 0 ≤ credit pr m e := by
  unfold credit
  split
  · norm_num [b₃,grid]
  exact le_rfl

theorem liability_bound {l' h' e' v' : ℚ} (hl : l ≤ l') (hh : h' ≤ h)
    (he : e' ≤ u) (hv : v' ≤ v) (pr : Bool) (m j e : ℕ) (many : Bool) :
    liability l' h' pr m j e many e' v' ≤ liability l h pr m j e many u v := by
  have hh' : (if 0 < 2-j-e then h'*d else 0) ≤ (if 0 < 2-j-e then h*d else 0) := by
    split
    · exact mul_le_mul_of_nonneg_right hh (by norm_num [d,grid])
    exact le_rfl
  have he' : (if 0 < e then e' else 0) ≤ (if 0 < e then u else 0) := by split <;> first | assumption | rfl
  have hv' : (if 0 < j then v' else 0) ≤ (if 0 < j then v else 0) := by split <;> first | assumption | rfl
  have hl' := mul_le_mul_of_nonneg_left hl (credit_nonnegative pr m e)
  have hb := mul_le_mul_of_nonneg_left hl (show 0 ≤ b by norm_num [b,grid])
  unfold liability
  dsimp only
  apply add_le_add
  · linarith only [hl']
  exact max_le_max le_rfl (add_le_add (by linarith only [hb])
    (max_le_max le_rfl (max_le_max hh' (max_le_max he' hv'))))

theorem mix_income (hi : W.In s f) (hr : z.range W.kind j) :
    X W.high W.f1 z.v z.t ≤ X s f z.v z.t ∧ Z W.high W.f1 z.v z.t ≤ Z s f z.v z.t := by
  have ha := mul_le_mul_of_nonneg_right hi.2.1 (Action.credit hr)
  have hb := mul_le_mul_of_nonneg_right hi.2.2.2 (mul_nonneg r_pos.le hr.1)
  unfold X Z
  constructor <;> linarith only [ha,hb]

theorem relief (hi : W.In s f) :
    missingRelief W.low W.f1 W.kind.preferred ≤ missingRelief s f W.kind.preferred := by
  unfold missingRelief
  split
  · apply min_le_min le_rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num [omega₀,grid])
    have hx := mul_le_mul_of_nonneg_left hi.2.2.2 (show 0 ≤ R by norm_num [R,quoteCap])
    exact max_le_max le_rfl (by linarith only [hi.1,hx])
  exact le_rfl

def known (k : Kind) (s f : ℚ) (t : Base) (j : State) (z : Action) :=
  ∀ i ∈ pairs, ∀ many : Bool, ∀ q₁ q₂ P₁ P₂, Permits q₁ P₁ → Permits q₂ P₂ →
    let V := if many then Z s f z.v z.t else X s f z.v z.t
    let q := (doubleShare i.2.1 many:ℚ)/2
    t.loan j + liability s s k.preferred i.1 i.2.1 i.2.2 many
       (earlyLoss s P₁) (finalLoss s q k.preferred P₂) ≤ V

theorem mixed_known (hi : W.In s f) (hr : z.range W.kind j)
    (hd : dominated W E) (hb : pairBox W E t j z) : known W.kind s f t j z := by
  intro i hi' many q₁ q₂ P₁ P₂ h₁ h₂
  obtain ⟨hx,hz⟩ := mix_income hi hr
  have ht := liability_bound hi.1 hi.2.1 (loss_inside hd h₁ hi.2.1).1
    ((loss_inside hd h₂ hi.2.1).2 i.2.1 many) W.kind.preferred i.1 i.2.1 i.2.2 many
  cases many with
  | false => exact (add_le_add_right ht _).trans ((hb.1 i hi').1.trans hx)
  | true => exact (add_le_add_right ht _).trans ((hb.1 i hi').2.trans hz)

theorem mixed_unknown (hi : W.In s f) (hr : z.range W.kind j)
    (hb : pairBox W E t j z) :
    t.loan j+t.grant j f-(1-Q) ≤ X s f z.v z.t ∧
    t.loan j+t.grant j f+K-missingRelief s f W.kind.preferred ≤ Z s f z.v z.t := by
  obtain ⟨hx,hz⟩ := mix_income hi hr
  have ht := (shifted_tax t j hi.2.2.2).2
  constructor
  · linarith only [hx,ht,hb.2.1]
  linarith only [hz,ht,hb.2.2,relief hi]

end
end R67.Price
