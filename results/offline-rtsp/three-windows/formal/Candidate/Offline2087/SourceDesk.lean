import Candidate.Offline2087.Acquired
import Candidate.Offline2087.PanelInput
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Price Payment

namespace Source
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {f : ∀ i, Offer.Flow (V i)} {w : ∀ i, Offer.Flow.WindowData (V i)}
    {x : ∀ i, V i} {e : ∀ i, Edge (V i)} {a : ∀ i, Tape (V i)}
    {t : ∀ i, ArcId (V i)} {p : I → Rat} {j : I → Nat}
    {o : ∀ i, V i → Bool} {R : ∀ i, Rotation (V i)} {z : I → Circle.Cell}

    {L : ∀ i, Layers (V i)} {d : ∀ i, Space (V i)}
    {g : ∀ i, Graph (V i)} {u : I → Slot} {D : I → Rat}

theorem static (a : Source n s V L) (h : Apply n s (fun i => fare (d i))) :
    Calc n s (fun i => ((L i).dummy (d i)).ordinary (d i)) :=
  a.vertices.staticTrip a.vertices.data a.root h

theorem mst (a : Source n s V L) (h : Apply n s (fun i => fare (d i))) :
    Ready n s (fun i => ((L i).dummy (d i)).M) :=
  (a.vertices.forest a.vertices.data a.ports a.root h).sumOn h

theorem extent (a : Source n s V L) (h : Apply n s (fun i => fare (d i))) :
    Ready n s (fun i => (L i).extent (d i)) :=
  (Program.via h a.root (a.static h)).ratMin ((a.mst h).ratAdd (a.labels.const (1/2:Rat)))

omit dv fv in
theorem income (a : Source n s V L) (j : Nat) :
    Apply n s (fun i v => (L i).income v j) := by
  intro J y k v ctx m
  have b := a.pull k ctx
  apply Ready.calc
  apply b.labels.calc.sumOn (f:=fun i t =>
    if Layers.used j t then (L (k i)).demand t (v i) else 0)
  intro U z p t c b'
  have r := (b.demand.pull p c).atArg (b'.pair (m.pull p c))
  exact (((decode b').snd.fst.le (c.const j)).ite r.use (c.const 0)).calc

theorem expense (a : Source n s V L) (v : Calc n s u) (q : Calc n s e) :
    Ready n s (fun i => (L i).expenses (u i) (e i)) := by
  have p := direction_code a.vertices q
  have b := (a.price.atArg (v.pair q)).use
  have c := (a.price.atArg (v.pair (reverse_code q))).use
  exact ((q.fst.eq q.snd).ite (b.const 0) (p.ite (b.ratAdd c) (b.const 0))).same
    (fun i => by simp only [Layers.expenses,collapse,decide_eq_true_eq])

theorem bundle (a : Source n s V L) (j : Nat) :
    Apply n s (fun i => (L i).bundle (Layers.used j)) := by
  intro J y k v ctx m
  have b := a.pull k ctx
  apply Ready.calc
  apply b.labels.calc.sumOn (f:=fun i t =>
    if Layers.used j t then (L (k i)).expenses t (v i) else 0)
  intro U z p t c b'
  have r := (b.pull p c).expense b' (m.pull p c)
  exact (((decode b').snd.fst.le (c.const j)).ite r (c.const 0)).calc

omit dv fv in
theorem purchased (r : Calc n s g) {z : ∀ i, Edge (V i) → Rat} (h : Apply n s z) :
    Calc n s (fun i => issue (g i) (z i)) :=
  r.map (fun i e => (e,z i e)) (fun u c => u.pair ((h.pull Visit.i c).atArg u))

omit dv fv in
theorem scaled {F : ∀ i, Fund (V i)} (r : Calc n s F) (q : Rat) :
    Calc n s (fun i => Payment.scale q (F i)) :=
  r.map (fun _ t => (t.1,q*t.2)) (fun u c => u.fst.pair (((c.const q).ratMul u.snd.use).calc))

theorem sooner (a : Source n s V L) (valid : ∀ i, (L i).Timed (d i)) (j : Nat) :
    Calc n s (fun i => ((L i).flow (d i)).sooner j) := by
  have b := purchased a.vertices.graph.data (a.bundle j)
  apply b.same
  intro i
  have e := (Layers.bundle_used (L:=L i) (j:=j) (fun t m => ((valid i).bands _ m).tagged)).1
  rw [←e]
  rfl

theorem supply (a : Source n s V L) (valid : ∀ i, (L i).Timed (w i).d)
    (metric : Apply n s (fun i => fare (w i).d)) (tree : Calc n s (fun i => (w i).tree))
    (root : ∀ j<3, Calc n s (fun i => (w i).root j)) (diam : Ready n s (fun i => (w i).D)) :
    Desk n s V (fun i => (L i).flow (w i).d) w := by
  refine ⟨a.vertices,a.ports,a.root,a.extent metric,?_,metric,diam,tree,root,?_⟩
  · intro j J y k v ctx t
    have u := ((a.income j).pull k ctx).atArg t
    exact u.same (fun i => ((valid _).toGood.income _ _).symm)
  · intro j _
    have x := scaled (a.sooner valid j) Tail.q
    have y := scaled (a.sooner valid 0) (Offer.Flow.third j)
    have t : Calc n s (fun i => buy (w i).tree) :=
      purchased tree (z:=fun _ _ => 1) (fun ⦃_ _⦄ _ _ ctx _ => (ctx.const (1:Rat)).calc)
    exact (x.append y).append (scaled t (2*(Tail.q+Offer.Flow.third j)))
end Source
end Offline2087.Channel
