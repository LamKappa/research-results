import RP.SF165.Rate.Graph.Quoted

/-! The two extensions occupy disjoint time portions. Neither the base
fee nor the unused edge rate is doubled in the convex combination. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E D : Type} [DecidableEq X] [DecidableEq D]
  {F A : Finset E} {s : E → Mask D} {R : Finset D} {r e f : E}
  {G : Ends X ↥A} {h i j k : ↥A} {W : Submodule Bit (Mask D)}
  {p : Selection G h} {x y z : Mask D} {Ask : Mask D → Prop}

variable [Fintype D] {I B : Finset (Mask D)} {fee : Mask D → ℚ} {w : E → ℚ} {L : ℚ}

theorem listing_sum (G : Ends X ↥A) (R : Finset D) (s : E → Mask D) (h : ↥A)
    (W : Submodule Bit (Mask D)) (p : Selection G h)
    (I : Finset (Mask D)) (fee : Mask D → ℚ) :
    (∑ i ∈ I,(listing G R s h W p).price (clip R i) * fee i) =
    (∑ i ∈ inner R W I,fee i) +
      Cfg.portion * (∑ i ∈ I \ inner R W I,
        ordinaryExtra (labels R s A) h W (clip R i)*fee i) +
      (1-Cfg.portion) * (∑ i ∈ I \ inner R W I,
        jointExtra G (labels R s A) h W p (clip R i)*fee i) := by
  let c := listing G R s h W p
  have hin : (∑ i ∈ inner R W I,c.price (clip R i) * fee i)=∑ i ∈ inner R W I,fee i := by
    apply sum_congr rfl
    intro i hi
    have hx : c.inside (clip R i) := (mem_inner.mp hi).2
    rw [Ledger.Card.price,ite_eq_left hx,one_mul]
  rw [←sum_sdiff (inner_sub R W I),hin,add_comm,add_assoc]
  congr 1
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hx : ¬ c.inside (clip R i) := fun h => hn (mem_inner.mpr ⟨hi,h⟩)
  rw [Ledger.Card.price,ite_eq_right hx]
  simp only [listing,add_mul,mul_assoc]

theorem combine_income {u x y z b : ℚ} (hx : u+z+x ≤ b) (hy : u+z+y ≤ b) :
    u+Cfg.portion*x+(1-Cfg.portion)*y+z ≤ b := by
  linarith only [mul_le_mul_of_nonneg_left hx portion_range.1,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr portion_range.2)]

variable {V : Type} [Fintype X] {g : Net V E D} {P : Finset E}

theorem View.trading (a : View F s R r A G h) (hr : g.Routing P F s)
    (hh : s r ∈ I) (hb : Base (labels R s A) R h B) (hs : B ⊆ I)
    (hq : faithful (clip R) (rows id I)) (hf : ∀ i ∈ I,0 ≤ fee i)
    (hw : ∀ e ∈ F,0 ≤ w e) (hc : Ceiling F s R I fee w L)
    (p : Selection G h) (hp : ∀ Z : Zone G h,Z.Order (p Z)) :
    Ledger.Trading F s R (s r) I fee w L (listing G R s h (baseSpace R B) p) := by
  have ha := a.single_income hr hc hh
  have hx := a.ordinary_income hr hb hs hq hf hw hc
  have hy := a.joint_income hr hb hs hq hf hw hc p hp
  have hb' := combine_income hx hy
  unfold Ledger.Trading
  rw [listing_sum]
  simp only [listing]
  exact ⟨ha,hb'⟩

end
end R65.Rate.Graph
