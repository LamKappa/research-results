import Candidate.Offline2087.PowerProgram
import Candidate.Offline2087.Marginals
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer
def fields (s : Slot) := (s.number,s.tag,s.clock,s.amount)
scoped instance slotCodec : Codec Slot := ⟨fun s => encode (fields s)⟩
scoped instance slotFaith : Faithful Slot where
  inj := by
    intro v w h
    have q : fields v=fields w := Faithful.inj h
    cases v;cases w;simp [fields] at q;grind

structure Source {I : Type} (n : I → Nat) (s : I → Expr) (V : I → Type)
    [∀ i, Codec (V i)] (a : ∀ i, Layers (V i)) : Prop where
  vertices : Pool n s (fun i => (a i).vs)
  ports : Calc n s (fun i => (a i).ports)
  root : Calc n s (fun i => (a i).root)
  labels : Ready n s (fun i => (a i).slots)
  demand : Apply n s (fun i (u : Slot × V i) => (a i).demand u.1 u.2)
  price : Apply n s (fun i (u : Slot × Edge (V i)) => (a i).price u.1 u.2)
  occurrence : Apply n s (fun i (u : Slot × V i) => (a i).actual u.1 u.2)

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {a : ∀ i, Layers (V i)} {t : I → Slot} {q : ∀ i, ArcId (V i)}
    {v : ∀ i, V i} {e : ∀ i, Edge (V i)} {l : I → List Slot}

omit dv fv in
theorem reverse_code (h : Calc n s e) : Calc n s (fun i => rev (e i)) := h.snd.pair h.fst

omit dv fv in
theorem orientation (h : Calc n s q) : Calc n s (fun i => orient (q i)) :=
  Calc.ifThen h.snd.snd.use (reverse_code h.snd.fst) h.snd.fst

theorem direction_code {vs : ∀ i, List (V i)} (pool : Pool n s vs) (h : Calc n s e) :
    Ready n s (fun i => forward (vs i) (e i)) :=
  (Program.indexBits pool.data h.fst).value.le (Program.indexBits pool.data h.snd).value

theorem addr_code {vs : ∀ i, List (V i)} (pool : Pool n s vs) (u : Calc n s t) (h : Calc n s e) :
    Calc n s (fun i => addr (vs i) (t i) (e i)) :=
  Calc.ifThen (direction_code pool h) (u.pair (h.pair (u.code.const false).calc))
    (u.pair ((reverse_code h).pair (u.code.const true).calc))

namespace Source
omit dv fv in
theorem pull (h : Source n s V a) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    Source (fun j => n (k j)) y (fun j => V (k j)) (fun j => a (k j)) :=
  ⟨h.vertices.pull k ctx,h.ports.pull k ctx,h.root.pull k ctx,h.labels.pull k ctx,
    h.demand.pull k ctx,h.price.pull k ctx,h.occurrence.pull k ctx⟩

theorem directed (h : Source n s V a) (x : Calc n s t) :
    Apply n s (fun i => (a i).directed (t i)) := by
  intro J y k e ctx p
  have u := h.pull k ctx
  have v := x.pull k ctx
  have f := (u.price.atArg (v.pair p)).use
  have g := (u.price.atArg (v.pair (reverse_code p))).use
  have mark := (p.fst.member u.ports).and (p.snd.member u.ports)
  have t := mark.ite (f.const (1:Rat)) (f.const (0:Rat))
  exact (((f.ratAdd g).ratDiv (f.const 2)).ratAdd t).calc.same
    (fun j => by simp only [Layers.directed,Channel.load,bridge,Bool.and_eq_true,decide_eq_true_eq])

omit dv fv in
theorem target (h : Source n s V a) (u : Calc n s l) :
    Apply n s (fun i => (a i).target (l i)) := by
  intro J y k v ctx p
  have z := h.pull k ctx
  have atSite : Apply (fun j => n (k j)) y (fun j x => (a (k j)).demand x (v j)) := by
    intro U r g m a b
    have out := (z.demand.pull g a).atArg (b.pair (p.pull g a))
    exact out
  exact ((u.pull k ctx).sumOn atSite).calc

theorem rootProgram (h : Source n s V a) (u : Calc n s l) :
    Split.RootProgram n s (fun i => Tape (V i)) V (fun i => (a i).base (l i)) := by
  intro J y k z ctx p
  have w := h.pull k ctx
  have port := p.snd.member w.ports
  have root := (u.pull k ctx).any (fun j x => (a (k j)).actual x (z j).2)
    (fun v t => ((w.occurrence.pull Visit.i t).atArg (v.pair (p.snd.pull Visit.i t))).use)
  have hit := p.fst.any (fun j a => decide ((orient a).2=(z j).2))
    (fun v t => (orientation v).snd.eq (p.snd.pull Visit.i t))
  exact ((port.or root).or hit).calc

theorem one {old : ∀ i, Distribution.Table (Tape (V i))}
    (h : Source n s V a) (u : Calc n s l) (p : Calc n s t) (data : Calc n s old)
    (good : ∀ i, Split.Inputs (a i).vs (a i).root ((a i).base (t i::l i)) (old i)
        ((a i).target (t i::l i)) ((a i).demand (t i)) ((a i).directed (t i))) :
    Calc n s (fun i => (a i).produce (t i) (l i) (old i)) := by
  have need : Apply n s (fun i => (a i).demand (t i)) :=
    by
      intro J y k x ctx v
      have out := (h.demand.pull k ctx).atArg ((p.pull k ctx).pair v)
      exact out
  have z := Split.Code.extend h.vertices h.root (h.rootProgram (p.cons u)) data
    (h.directed p) (h.target (p.cons u)) need good
  unfold Layers.produce Distribution.map
  apply z.map (fun i x => (Channel.append (a i).vs (t i) x.1,x.2))
  intro y v c
  have q := h.pull Visit.i c
  have x := p.pull Visit.i c
  have tags := v.fst.snd.map (fun j e => addr (a j.i).vs (t j.i) e)
    (fun e m => addr_code (q.vertices.pull Visit.i m) (x.pull Visit.i m) e)
  exact (tags.append v.fst.fst).pair v.snd

end Source
end Offline2087.Channel
