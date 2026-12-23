import Candidate.BidBits
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

variable {f : I → Dock.Rule} {t : I → Rat}

theorem ReadDock.stampAt (h : ReadDock N s m r L) (x : Calc N s v) (b : Ready N s f) :
    Ready N s (fun i => (m i).sampleTime (r i) (f i) (v i)) := by
  have begin := h.reading x
  have lower := (h.rateNow x begin).ratLe (h.rateNow x h.time)
  exact (b.snd.snd.fst.ite (lower.ite begin h.time) h.time).same
    (fun i => by simp [Dock.sampleTime,Advance.sample])

theorem ReadDock.willing (h : ReadDock N s m r L) (x : Calc N s v) (b : Ready N s f) :
    Calc N s (fun i => (m i).booking (r i) (f i) (v i)) := by
  have yes := b.snd.fst.and (((b.fst.const 0).ratLt b.fst).and (b.fst.ratLt (b.fst.const 1)))
  have val := h.sales x (((b.fst.const 40).ratMul b.fst).floor.posPart)
  have empty : Calc N s (fun i => (none : Option (List (V i)×List (V i)))) :=
    PT.const x.input .tip
  exact (Calc.ifThen yes val.snd.some empty).same (fun i => by simp [Dock.booking,Dock.codeOf])

theorem play_wait {A : Type} [DecidableEq A] (d : Space A) (pool : List A) (x : A)
    (l : List A) (r : A→Rat) (stamp q c : Rat) (v : Option (List A×List A)) :
    (if decide (q*via d x x l≤c) then ([],l)
      else v.getD (Refill.fixedPlan d pool x l (decide (1/2<q)) q r stamp)) =
      advertised d pool x l r stamp q c v := by
  unfold advertised
  simp only [decide_eq_true_eq]
  cases v <;> rfl

theorem ReadDock.playAt (h : ReadDock N s m r L) (x : Calc N s v) (a : Action) :
    Calc N s (fun i => (m i).prepay (r i) a (v i)) := by
  have order := h.rule x a
  have jobs := h.ring x
  have q := h.stampAt x order
  have length := h.raw.vertices.via x x jobs h.raw.metric
  have loss := (h.amount x a).snd.snd.fst
  have skip := (order.fst.ratMul length).ratLe loss
  have mode := (order.fst.const (1/2:Rat)).ratLt order.fst
  have first := h.raw.vertices.tryFill h.raw.metric h.days x jobs q mode order.fst
  have play := (h.willing x order).getD first
  have blank : Calc N s (fun i => ([] : List (V i))) := PT.const x.input .tip
  apply (Calc.ifThen skip (blank.pair jobs) play).same
  intro i
  exact play_wait (m i).d (m i).pool (v i) ((m i).rings (v i)) (r i)
    ((m i).sampleTime (r i) ((m i).instruction a (v i)) (v i))
    ((m i).instruction a (v i)).1 ((m i).amounts (r i) a (v i)).2.2.1
    ((m i).booking (r i) ((m i).instruction a (v i)) (v i))

end OnlineRTSP.Bit

