import Candidate.Offline2087.Assembled
import Candidate.Offline2087.LayerCode
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Price Payment

structure Desk {I : Type} (n : I → Nat) (s : I → Expr) (V : I → Type)
    [∀ i, Codec (V i)] (f : ∀ i, Offer.Flow (V i))
    (w : ∀ i, Offer.Flow.WindowData (V i)) : Prop where
  vertices : Pool n s (fun i => (f i).vs)
  ports : Calc n s (fun i => (f i).ports)
  root : Calc n s (fun i => (f i).r)
  hours : Ready n s (fun i => (f i).h)
  score : ∀ j : Nat, Apply n s (fun i x => values ((f i).Y x) j)
  metric : Apply n s (fun i => fare (w i).d)
  radius : Ready n s (fun i => (w i).D)
  connect : Calc n s (fun i => (w i).tree)
  anchors : ∀ j<3, Calc n s (fun i => (w i).root j)
  funds : ∀ j<3, Calc n s (fun i => (f i).bank (w i).tree j)

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {f : ∀ i, Offer.Flow (V i)} {w : ∀ i, Offer.Flow.WindowData (V i)}
    {x : ∀ i, V i} {e : ∀ i, Edge (V i)} {a : ∀ i, Tape (V i)}
    {t : ∀ i, ArcId (V i)} {p : I → Rat} {j : I → Nat}
    {o : ∀ i, V i → Bool} {R : ∀ i, Rotation (V i)} {z : I → Circle.Cell}

theorem decode {t : I → Slot} (r : Calc n s t) : Ready n s (fun i => fields (t i)) :=
  r.use

omit dv fv in
theorem band (u : Calc n s t) : Ready n s (fun i => (t i).1.tag) := (decode u.fst).snd.fst

omit dv fv in
theorem late_code (l : Calc n s a) (v : Ready n s j) :
    Calc n s (fun i => late (a i) (j i)) := by
  have p := l.filter (fun i x => decide (j i<x.1.tag))
    (fun x ctx => (v.pull Visit.i ctx).lt (band x))
  exact p.map (fun _ => orient) (fun x _ => orientation x)

theorem below_code {vs : ∀ i, List (V i)} {g : ∀ i, Graph (V i)}
    (p : Pool n s vs) (u : Calc n s g) (v : Calc n s x) :
    Apply n s (fun i => below (g i) (x i)) := by
  have r : Apply n s (fun i => Growth.single (x i)) :=
    fun ⦃_ _⦄ k _ ctx t => (t.eq (v.pull k ctx)).calc
  have b := Split.graft_code p r u
  intro J y k z ctx q
  exact (Split.reached_code (r.pull k ctx) (b.pull k ctx) q).calc

namespace Desk
omit dv fv in
theorem pull (h : Desk n s V f w) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    Desk (fun j => n (k j)) y (fun j => V (k j)) (fun j => f (k j)) (fun j => w (k j)) :=
  ⟨h.vertices.pull k ctx,h.ports.pull k ctx,h.root.pull k ctx,h.hours.pull k ctx,
    fun j => (h.score j).pull k ctx,h.metric.pull k ctx,h.radius.pull k ctx,
    h.connect.pull k ctx,fun j b => (h.anchors j b).pull k ctx,fun j b => (h.funds j b).pull k ctx⟩

theorem minimum (h : Desk n s V f w) (l : Calc n s a) (v : Calc n s x) (j : Nat) :
    Ready n s (fun i => height (f i) (a i) (x i) j) := by
  have area := below_code h.vertices (late_code l (h.hours.const j)) v
  have choose := (h.vertices.data.masked area).cheapest v (h.score j)
  exact ((h.score j).atArg choose).use

theorem beginning {q : I → Vector3} (k : Ready n s j) (a : ∀ m, Ready n s (fun i => q i m)) :
    Ready n s (fun i => first (j i) (q i)) := by
  have test (u : Nat) := ((k.const u).lt k).and ((k.const (0:Rat)).ratLt (a u))
  exact ((test 0).ite (k.const 0) ((test 1).ite (k.const 1) ((test 2).ite (k.const 2) k))).same
    (fun i => by simp only [first,Bool.and_eq_true,decide_eq_true_eq])

theorem starts (h : Desk n s V f w) (l : Calc n s a) (u : Calc n s t) :
    Ready n s (fun i => (panel (f i) (a i)).start (t i)) :=
  beginning (q:=fun i => height (f i) (a i) (orient (t i)).2) (band u)
    (h.minimum l (orientation u).snd)

end Desk
end Offline2087.Channel
