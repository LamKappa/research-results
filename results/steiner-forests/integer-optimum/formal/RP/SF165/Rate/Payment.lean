import RP.SF165.Rate.Envelope
import RP.SF165.Rate.Strategy

/-! The envelope disappears from the final contract: all prices, including
those of the structural receipts, are evaluated at the actual rational point. -/
namespace R65.Rate
open Cfg

theorem Covers.margin_le {P Q : Board} (h : Covers P Q)
    (k : Kind) (g : Signal) (hg : 0 ≤ g.allow) (z : Body) (b : Bill) :
    margin k g P z b ≤ margin k g Q z b := by
  rcases P with ⟨p,p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈⟩
  rcases Q with ⟨q,q₁,q₂,q₃,q₄,q₅,q₆,q₇,q₈⟩
  have he : p = q := h.point
  subst q
  cases b with
  | ordinary c =>
    unfold margin
    cases c
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.one hg)
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.two hg)
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.one hg)
    exact le_rfl
  | early b c =>
    cases c <;> exact le_rfl
  | normal db => exact sub_le_sub le_rfl (h.normal db)
  | critical cut => exact sub_le_sub le_rfl (h.pureFee _ cut)
  | pair => exact sub_le_sub le_rfl (h.pair false _)
  | wide => exact sub_le_sub le_rfl (h.pair true _)
  | three => exact sub_le_sub le_rfl h.triple
  | ut1 => exact add_le_add le_rfl h.relief
  | ut2 => exact sub_le_sub (add_le_add le_rfl h.relief) le_rfl
  | large _ _ _ => exact sub_le_sub le_rfl h.extra
  | _ => exact le_rfl

structure Paid (k : Kind) (s f : ℚ) (miss : Bool) (z : Action) : Prop where
  valid : Valid k s f
  signal_ok : ∃ j, z.toSignal = signal miss j
  range : z.bounds k miss
  plans : ∀ real, Permits (z.toSignal.role k real) (z.plan real)
  absent : miss = true → ∀ real, z.plan real = idle
  same : k.pr = false → z.plan false = z.plan true
  timing : timed k miss z.toSignal z.toBody
  money : ∀ b ∈ bills k miss z.toSignal, -σ ≤ margin k z.toSignal (contract k s f) z.toBody b

theorem read_same {k : Kind} (hk : k.pr = false) (B : Bank) (miss : Bool) (j : Index) :
    (read k B miss j).plan false = (read k B miss j).plan true := by
  simp [read,Raw.read,Signal.role,hk]

theorem Cell.same (c : Cell) {k : Kind} (hk : k.pr = false) (m : W3) (miss : Bool) (j : Index) :
    (c.answer k m miss j).plan false = (c.answer k m miss j).plan true := by
  simp only [Cell.answer,Body.avg,read_same hk]

variable {k : Kind} {s f : ℚ} {miss pr : Bool}
theorem Cell.paid {c : Cell} {p : Patch} {m : W3} (hc : c.OK k p) (hm : m.Good)
    (he : Point.avg m p = ⟨s,f⟩) (hv : Valid k s f) (miss : Bool) (j : Index) :
    Paid k s f miss (row miss (c.answer k m miss) j) := by
  refine ⟨hv,⟨j,rfl⟩,Cell.bounded hc hm miss j,Cell.plan c k hm miss j,
    ?_,fun hk => Cell.same c hk m miss j,Cell.timing hc hm miss j,?_⟩
  · intro hm'
    subst miss
    exact Cell.absent c k hm j
  intro b hb
  have cover := covered hc.1 hm c.ignore
  rw [he] at cover
  exact (Cell.money hc hm miss j hb).trans
    (cover.margin_le k (signal miss j) (signal_bounds miss j).1 _ _)

theorem Atlas.paid (A : Atlas) (h : Valid k s f) (miss : Bool) (j : Index) :
    Paid k s f miss ((A.profile h miss).act j) := by
  obtain ⟨hw,p,hp,he⟩ := A.located h
  exact Cell.paid hp hw he h miss j

theorem Atlas.action_paid (A : Atlas) (h : Valid (classify pr s) s f) (miss : Bool) (j : Index) :
    Paid (classify pr s) s f miss (A.action pr s f miss j) :=
  A.paid h miss j

end R65.Rate
