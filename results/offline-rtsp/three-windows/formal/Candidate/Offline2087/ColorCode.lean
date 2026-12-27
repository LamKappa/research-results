import Candidate.Offline2087.ColorWitness

namespace Offline2087.Color
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Offline2087.Program
open scoped Offline2087.LP

structure Supplied {I : Type} (n : I → Nat) (s : I → Expr) (C V : I → Type)
    [∀ i, Codec (C i)] [∀ i, Codec (V i)] (a : ∀ i, System (C i) (V i)) : Prop where
  colors : Pool n s (fun i => (a i).labels)
  points : Pool n s (fun i => (a i).vs)
  first : Calc n s (fun i => (a i).seed)
  start : Calc n s (fun i => (a i).root)
  via : Calc n s (fun i => (a i).ports)
  openAt : Apply n s (fun i (x : C i × V i) => (a i).eligible x.1 x.2)
  metric : Apply n s (fun i => (a i).cost)
  charge : Apply n s (fun i => (a i).budget)

namespace Supplied
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [c : ∀ i, Codec (C i)] [ec : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [v : ∀ i, Codec (V i)] [ev : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {a : ∀ i, System (C i) (V i)} {i : ∀ j, C j} {x : ∀ j, V j} {e : ∀ j, Edge (V j)}

omit ec fc ev fv in
theorem pull (h : Supplied n s C V a) {J : Type} {z : J → Expr} (p : J → I)
    (u : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Supplied (fun j => n (p j)) z (fun j => C (p j)) (fun j => V (p j)) (fun j => a (p j)) :=
  ⟨h.colors.pull p u,h.points.pull p u,h.first.pull p u,h.start.pull p u,h.via.pull p u,
    h.openAt.pull p u,h.metric.pull p u,h.charge.pull p u⟩

omit ec fc ev fv in
theorem X (q : Calc n s i) (m : Calc n s e) : Calc n s (fun j => xKey (i j) (e j)) :=
  q.pair (m.fst.pair m.snd.some)

omit ec fc ev fv in
theorem Y (q : Calc n s i) (m : Calc n s x) : Calc n s (fun j => yKey (i j) (x j)) :=
  q.pair (m.pair (show Calc n s (fun j => (none : Option (V j))) from PT.const q.input .tip))

omit ec fc ev fv in
theorem variables (h : Supplied n s C V a) :
    Pool n s (fun i => (a i).keys) := by
  constructor
  · apply h.colors.data.flatMap (fun i => (a i).keysAt)
    intro z q ctx
    have k := h.points.data.pull Visit.i ctx
    have left := k.map (fun j => yKey j.a) (fun t u => Y (q.pull Visit.i u) t)
    have right := k.graph.map (fun j => xKey j.a) (fun t u => X (q.pull Visit.i u) t)
    exact left.append right
  · intro i x
    rcases x with ⟨k,z,y⟩
    refine List.mem_flatMap.mpr ⟨k,h.colors.full _ _,?_⟩
    cases y with
    | none => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,h.points.full i z,rfl⟩)
    | some y => exact List.mem_append_right _ (List.mem_map.mpr
        ⟨(z,y),in_complete.mpr ⟨h.points.full _ _,h.points.full _ _⟩,rfl⟩)

omit ec fc ev fv in
theorem price (h : Supplied n s C V a) (q : Calc n s i) :
    Calc n s (fun j => (a j).charge (i j)) := by
  have p := h.points.data.graph.map (fun j e => (xKey (i j) e,(a j).cost e))
    (fun e u => (X (q.pull Visit.i u) e).pair ((h.metric.pull Visit.i u).atArg e))
  exact p.pair (h.charge.atArg q)

omit ec fc in
theorem rep (h : Supplied n s C V a) (m : Calc n s x) :
    Calc n s (fun j => (a j).rep (x j)) :=
  (Calc.ifThen (m.member h.via) h.start m).same
    (fun j => by simp only [System.rep,decide_eq_true_eq])

omit ec fc in
theorem supply (h : Supplied n s C V a) (m : Calc n s x) (b : Rat) :
    Calc n s (fun j => (a j).supply (x j) b) := by
  have z := h.colors.data.map (fun j k => (yKey k (x j),b))
    (fun q t => (Y q (m.pull Visit.i t)).pair (t.const b).calc)
  have hit := m.member h.via
  have v : Ready n s (fun j => (a j).want (x j)) :=
    (hit.ite (hit.const (0:Rat)) (hit.const 1)).same
      (fun j => by simp only [System.want,decide_eq_true_eq])
  exact z.pair ((v.const b).ratMul v).calc

omit ec fc ev fv in
theorem openRow (h : Supplied n s C V a) (q : Calc n s i) (m : Calc n s x) :
    Calc n s (fun j => (a j).allow (i j) (x j)) := by
  have op := (h.openAt.atArg (q.pair m)).use
  have v := op.ite (op.const (1:Rat)) (op.const 0)
  exact ((Y q m).pair (op.const (1:Rat)).calc).singleton.pair v.calc

omit ec fc in
theorem constraints (h : Supplied n s C V a) :
    Calc n s (fun j => (a j).rows) := by
  have caps := h.colors.data.map (fun j => (a j).charge)
    (fun i t => (h.pull Visit.i t).price i)
  unfold System.rows
  apply caps.append
  apply h.points.data.flatMap
  intro z m u
  have base := h.pull Visit.i u
  have amt := base.supply m 1
  have lower := base.supply m (-1)
  apply amt.cons;apply lower.cons
  apply base.colors.data.map
  intro y p t
  exact (base.pull Visit.i t).openRow p (m.pull Visit.i t)

theorem link (h : Supplied n s C V a) (q : Calc n s i) :
    Apply n s (fun j => (a j).link (i j)) := by
  intro J y t k ctx code
  have g := h.pull t ctx
  have root := g.start.pair g.start
  let sign := fun j (v : Option (V (t j))) => match v with
    | none => ((a (t j)).root,(a (t j)).root)
    | some x => ((a (t j)).rep (k j).2.1,(a (t j)).rep x)
  have z : Calc (fun j => n (t j)) y (fun j => sign j (k j).2.2) := by
    apply code.snd.snd.option sign root
    intro K W f v _ c d
    have u := g.pull f c
    exact (u.rep (code.snd.fst.pull f c)).pair (u.rep d)
  exact (Calc.ifThen (code.fst.eq (q.pull t ctx)) z root).same
    (fun j => by simp only [System.link,sign,decide_eq_true_eq];cases (k j).2.2 <;> rfl)

theorem answer (h : Supplied n s C V a) :
    Calc n s (fun j => (a j).answer) := by
  letI : ∀ j, Indexed (Key (C j) (V j)) := fun j => ⟨(a j).keys,h.variables.full j⟩
  have p : Universe n s (fun j => Key (C j) (V j)) := h.variables
  have others : Calc n s (fun j => (a j).others) :=
    h.points.data.filter (fun j v => decide (v ∉ (a j).ports))
      (fun v c => (v.member (h.via.pull Visit.i c)).not.same (fun _ => by simp))
  have pairs : Calc n s (fun j => (a j).cuts) := by
    unfold System.cuts
    apply h.colors.data.flatMap
    intro z i u
    apply (others.pull Visit.i u).map
    intro y v t
    have q := i.pull Visit.i t
    have data := (h.pull Visit.i u).pull Visit.i t
    have keys := (p.pull Visit.i u).pull Visit.i t
    exact LP.store_demand keys v data.start (Y q v) (data.link q)
  exact LP.combined_program h.points p h.constraints pairs (Y h.first h.start)
    (h.first.code.const 2)

end Supplied
end Offline2087.Color
