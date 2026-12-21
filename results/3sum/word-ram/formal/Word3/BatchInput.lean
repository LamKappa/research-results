import Word3.BatchBits

/-! The two logical record streams work at different block addresses.
The second stream computes the unique shifted group of the right key. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
variable {Q : X → Task T w} {u : (x : X) → (Q x).Chunk}

variable (h : Interface C Q) (g : Group C Q u) (U : Panel.Engine T)
theorem pick_if {P : X → Prop} {d : DecidablePred P} {f g : X → ℤ}
    (p : @Tests X C P d) (v : Fast C f) (w : Fast C g) :
    Fast C (fun x => @ite ℤ (P x) (d x) (f x) (g x)) :=
  @Fast.ite X C f g P d p v w

theorem same_if {P Q : Prop} {d : Decidable P} {d' : Decidable Q} {a b c e : ℤ}
    (h : P ↔ Q) (ha : a=c) (hb : b=e) :
    @ite ℤ P d a b = @ite ℤ Q d' c e := by
  cases d <;> cases d' <;> simp_all

include h g

omit h in
theorem delta_series :
    Series C (N:=fun x => (Q x).l) (fun x => (Q x).delta (u x)) :=
  g.ids.map T.block.offset

theorem left_fast {i : (x : X) → Fin (Q x).data.left.card}
    (hi : NatFast C (fun x => (i x).val)) :
    NatFast C (fun x => leftSlot U.alpha (((Q x).records (u x)).left (i x))) ∧
    Fast C (fun x => ((Q x).records (u x)).f (i x)) := by
  have field := h.src.left.get C.self _ hi (fun x => (i x).isLt)
  have val := h.pay.first C.self _ hi (fun x => (i x).isLt)
  have d := delta_series g
  have z := Link.minus_series field.hi (d.map req)
  have r := Link.minus_series field.mid (d.map dest)
  have eq := Series.equal h.src.d field.direct g.direct
  refine ⟨?_,?_⟩
  · exact Panel.left_address U.alpha h.depth h.src.v (z.map Prod.fst)
      (z.map Prod.snd) r field.tail
  · apply (pick_if eq val (Fast.const C 0)).change
    intro x
    dsimp only [Task.records,Function.comp_apply,id_eq]
    exact same_if Iff.rfl rfl rfl

omit h g in
def rightSlotFor (x : X) (i : Fin (Q x).data.right.card) :=
  let r := ((Q x).records (u x)).right i
  rightAddr U.alpha r.1 r.2.2.1 ((Q x).column (u x) r.2.1) r.2.2.2

theorem right_fast {i : (x : X) → Fin (Q x).data.right.card}
    (hi : NatFast C (fun x => (i x).val)) :
    NatFast C (fun x => rightSlotFor (u:=u) U x (i x)) ∧
    Fast C (fun x => ((Q x).records (u x)).g (i x)) := by
  have field := h.src.right.get C.self _ hi (fun x => (i x).isLt)
  have val := h.pay.second C.self _ hi (fun x => (i x).isLt)
  have d := delta_series g
  have z := Link.minus_series (Link.neg_series field.hi) (d.map sndKey)
  have m := Link.plus_series g.direct (Link.plus_series field.direct field.direct)
  have bits := digit_name m
  have front := low (j:=fun x => (Q x).j) (fun x => (Q x).level) bits
  have last := high (j:=fun x => (Q x).j) (fun x => (Q x).level) bits h.merge.read
  have t₁ := Series.equal h.src.d (digit_origin m) g.origin
  have t₂ := Series.equal h.suffix last g.back
  refine ⟨?_,?_⟩
  · exact Panel.right_address U.alpha h.depth h.src.v z field.mid
      (g.shifted h front) field.tail
  · apply (pick_if t₁ (pick_if t₂ val (Fast.const C 0)) (Fast.const C 0)).change
    intro x
    dsimp only [Task.records,Function.comp_apply,id_eq,Panel.sent,Panel.mark]
    rw [← ite_and]
    exact same_if Iff.rfl rfl rfl

end Word3.DenseJob
