import Candidate.PickTime
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

theorem ReadDock.indexed (h : ReadDock N s m r L) (x : Calc N s v) :
    Listed N s (fun i => (m i).indexed (v i)) := by
  apply listed_find x.input
  intro k _
  exact x.member (h.bins.bucket k)

theorem ReadDock.options (h : ReadDock N s m r L) (x : Calc N s v) (k : Index) (a : Action) :
    Ready N s (fun i => (m i).trialRule (v i) k a) := by
  cases a with
  | direct => exact x.code.const (0,false,false,true)
  | bulk f q => exact x.code.const (q k,f && decide (0<q k ∧ q k<1),false,true)
  | keep w sel q => exact x.code.const (q k,false,false,sel k)
  | mix w v n i q f =>
    exact x.code.const ((if k=i then q else if k.val<n then 0 else 1),decide (k=i) && f,false,inner n k)
  | measured i q => exact x.code.const (if k=i then q else 0,false,decide (k=i),true)
  | front _ i _ q f => exact x.code.const (if k=i then q else 0,decide (k=i) && f,decide (k=i) && !f,true)
  | child i b =>
    have choose := x.member (h.bins.side i b)
    exact ((choose.ite (x.code.const (1:Rat)) (x.code.const 0)).pair
      (x.code.const (false,false,true))).same (fun j => by simp [Dock.trialRule,bag];rfl)

theorem ReadDock.rule (h : ReadDock N s m r L) (x : Calc N s v) (a : Action) :
    Ready N s (fun i => (m i).instruction a (v i)) := by
  apply (h.indexed x).byValue
  intro J p choice eq
  cases choice with
  | none =>
    exact ((x.code.reindex p).const ((0,false,false,false):Dock.Rule)).same
      (fun j => by simp only [Dock.instruction,eq];rfl)
  | some i =>
    exact ((h.pre p).options (x.pre p) i a).same
      (fun j => by dsimp only [Dock.instruction];rw [eq];rfl)

theorem Ready.rate {v : I→Rat} (q : Ready N s v) :
    Ready N s (fun i => Refill.rate (v i)) :=
  ((q.const 2).ratMul q).ratMin (q.ratAdd (q.const (1/2:Rat)))

theorem Ready.premium {l q c b : I→Rat} {u : I→Dock.Rule}
    (len : Ready N s l) (m : Ready N s q) (p : Ready N s c) (z : Ready N s b)
    (rule : Ready N s u) :
    Ready N s (fun i => Dock.premium (l i) (q i) (c i) (b i) (u i)) := by
  have first := rule.fst.ratMul ((m.ratDiv (p.const 2)).ratAdd p)
  have rem := (((p.const (3/2:Rat)).ratMul m).ratSub len).ratAdd z
  have second := ((p.const 1).ratSub rule.fst).ratMul rem
  exact rule.snd.fst.ite (first.ratAdd second) (rule.fst.rate.ratMul p)

theorem ReadDock.amount (h : ReadDock N s m r L) (x : Calc N s v) (a : Action) :
    Ready N s (fun i => (m i).amounts (r i) a (v i)) := by
  have q := h.rule x a
  have prev := q.snd.snd.fst.ite (h.realized x) (h.rates.1.atArg x).use
  have left := (h.remainder.atArg x).use
  have val := left.premium (h.mu.atArg x).use prev (h.rates.2.atArg x).use q
  exact left.pair (q.fst.pair (val.pair q.snd.snd.snd))

end OnlineRTSP.Bit

