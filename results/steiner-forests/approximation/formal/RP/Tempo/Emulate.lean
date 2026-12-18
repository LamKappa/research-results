import RP.Tempo.Lex
import RP.Tempo.Machine

namespace Tempo.Bin

theorem size_rat (a : ℚ) : length a ≤ 2*Scale.limbs.volume a := by
  change 1+(1+length (decide (a.num<0))+length a.num.natAbs)+length a.den ≤ _
  have := digitSize (decide (a.num<0))
  have := number_size a.num.natAbs
  have := number_size a.den
  have := rank_log a.num.natAbs
  have := rank_log a.den
  simp only [Scale.volume]
  omega

theorem size_word (w : Word) : length w ≤ 3*Scale.limbs.size w := by
  induction w with
  | nil => exact le_rfl
  | cons a t ih =>
    rw [lengthCons,Scale.more]
    have := size_rat a
    have := Scale.at_least .limbs a
    omega

variable {I : Type} {x : I → Cell}
    {l u v : I → Word} {p : I → Prop}

theorem Easy.tag (hu : Easy x u) (hv : Easy x v) :
    Easy x (fun i => Tempo.pair (u i) (v i)) :=
  hu.count.castQ.cons (hu.append hv)

theorem Easy.firstField (h : Easy x l) : Easy x (fun i => first (l i)) :=
  (h.drop.cut (h.head (Easy.const _ 0)).num.abs).fst

theorem Easy.nextField (h : Easy x l) : Easy x (fun i => rest (l i)) :=
  (h.drop.cut (h.head (Easy.const _ 0)).num.abs).snd

theorem Knows.flag [DecidablePred p] (h : Knows x p) :
    Easy x (fun i => Tempo.flag (p i)) :=
  h.ite (Easy.const _ [1]) (Easy.const _ [0])

theorem Easy.operation (h : Easy x l) (op : Op) :
    Easy x (fun i => op.effect (l i)) := by
  have hf := h.firstField.head (Easy.const _ 0)
  have hr := h.nextField.head (Easy.const _ 0)
  cases op with
  | copy => exact h
  | literal v => exact const x v
  | head => exact (h.head (const x 0)).singleton
  | tail => exact h.drop
  | firstField => exact h.firstField
  | nextField => exact h.nextField
  | size => exact h.count.castQ.singleton
  | empty => exact h.empty.flag
  | lex => exact (h.firstField.wordLe h.nextField).flag
  | cat => exact h.firstField.append h.nextField
  | add => exact (hf.addRat hr).singleton
  | sub => exact (hf.subRat hr).singleton
  | mul => exact (hf.mulRat hr).singleton
  | div => exact (hf.divRat hr).singleton
  | floor => exact (h.head (const x 0)).roundDown.singleton

end Tempo.Bin
