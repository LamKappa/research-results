import RP.SF167.MixedPrices

namespace R67.Price
noncomputable section
variable {W : Box} {s f h v l : ℚ} {k : Kind} {j : State}
    {t : Base} {z : Action} {E : Envelope}

def point (k : Kind) (s f : ℚ) : Box := ⟨k,s,s,f,f⟩

theorem paid_three (hi : W.In s f) (hv : 0 ≤ v) (ht : threeBox W t j v) :
    threeBox (point W.kind s f) t j v := by
  have hs := mul_le_mul_of_nonneg_right hi.2.1 hv
  have hx := mul_le_mul_of_nonneg_left hi.1 (show 0 ≤ b-omega₀ by norm_num [b,grid,omega₀])
  constructor
  · intro m hm
    have h : threeCost s m ≤ threeCost W.low m := by
      unfold threeCost
      apply add_le_add_right
      apply max_le_max le_rfl
      linarith only [hx]
    exact (add_le_add_right h _).trans ((ht.1 _ hm).trans
      (show w+C+(r/3-W.high)*v ≤ w+C+(r/3-s)*v by linarith only [hs]))
  intro m hm
  have hg := (shifted_tax t j hi.2.2.2).2
  simp only [point]
  linarith only [hs,hg,ht.2 _ hm]

theorem paid_large (hi : W.In s f) (hv : 0 ≤ v) (x y p : ℚ)
    (ht : large W.low W.high W.f1 t j v x y p) :
    large s s f t j v x y p := by
  have hs := mul_le_mul_of_nonneg_right hi.2.1 hv
  have hx := mul_le_mul_of_nonneg_left hi.1 (show 0 ≤ b-omega₀ by norm_num [b,grid,omega₀])
  have hg := (shifted_tax t j hi.2.2.2).2
  have h' : max 0 (a-(b-omega₀)*s) ≤ max 0 (a-(b-omega₀)*W.low) :=
    max_le_max le_rfl (by linarith only [hx])
  constructor
  · linarith only [hs,h',ht.1]
  linarith only [hs,hg,ht.2]

structure Paid (k : Kind) (s f : ℚ) (t : Base) (j : State) (z : Action) : Prop where
  valid : t.valid k
  range : z.range k j
  early_ok : ∀ sh qa qb, early k j t z.v s s f sh qa qb
    (z.lengths sh qa qb).1 (z.lengths sh qa qb).2
  last_ok : j.present=true → ∀ real, required k real = true →
    lastPay s f z.v (t.bonus j) real (z.arrange k t j real)
  pure_ok : j.present=true → Obligations k s f (H s (t.bonus j) z.v) (B s (t.bonus j) z.v)
  known_ok : known k s f t j z
  unknown_ok : t.loan j+t.grant j f-(1-Q) ≤ X s f z.v z.t ∧
    t.loan j+t.grant j f+K-missingRelief s f k.preferred ≤ Z s f z.v z.t
  triple : threeBox (point k s f) t j z.v
  more : largeBox (point k s f) t j z.v

theorem leaf_sound {c : Cell} (hc : check W c = true) (hi : W.In s f) (hj : j ∈ states W.kind) :
    Paid W.kind s f c.tariff j (c.read j) := by
  unfold check at hc
  rw [Bool.and_eq_true] at hc
  have hd := dominates hc.1
  obtain ⟨ho,hv,all⟩ := of_decide_eq_true hc.2
  obtain ⟨hr,h₁,h₂,h₃,h₄,h₅⟩ := all _ hj
  have ht := Action.credit hr
  exact ⟨hv,hr,early_all hi hr h₁,fun h _ h' => last_inside hi (h₂ h).1 h',
    fun h => pure_inside ho hi ht hd (h₂ h).2,mixed_known hi hr hd h₃,
    mixed_unknown hi hr h₃,paid_three hi ht h₄,paid_large hi ht _ _ _ h₅.1,
    paid_large hi ht _ _ _ h₅.2.1,paid_large hi ht _ _ _ h₅.2.2⟩

abbrev Atlas := (k : Kind) → Checked (root k)
def read (A : Atlas) (k : Kind) (s f : ℚ) := (A k).tree.lookup s f

theorem certificate (A : Atlas) (hi : (root k).In s f) (hj : j ∈ states k) :
    Paid k s f (read A k s f).tariff j ((read A k s f).read j) := by
  obtain ⟨U,hu,he,hc⟩ := Table.enclosure (A k).valid hi
  have he' : U.kind = k := he.trans (by cases k <;> rfl)
  have hx := leaf_sound hc hu (j:=j) (by rw [he'];exact hj)
  rw [he'] at hx
  exact hx

end
end R67.Price
