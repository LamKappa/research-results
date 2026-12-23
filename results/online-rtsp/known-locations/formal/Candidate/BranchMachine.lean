import Candidate.HopTable
import Candidate.PackMachine
namespace OnlineRTSP.Bit
open Stack Network Branch
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Trail (V i)} {idx : I → Nat}


theorem Pool.layer (base : Pool n s pool) (data : Calc n s vs) (r : Calc n s roots)
    (root : Calc n s o) (cost : Apply n s w)
    (loc : ∀ i, roots i ⊆ vs i) (m : ∀ i, o i ∈ roots i) (pos : ∀ i, Nonnegative (vs i) (w i)) :
    Calc n s (fun i => Branch.layer (vs i) (roots i) (o i) (w i)) := by
  obtain ⟨tr,price⟩ := base.compute data r root cost loc m pos
  exact base.liftBack data r r tr (data.freeEdges price)

theorem Pool.both (base : Pool n s pool) (data : Calc n s vs) (r : Calc n s roots)
    (t : Calc n s late) (x : Calc n s hi) (root : Calc n s o) (cost : Apply n s w)
    (q : ∀ i, Request (vs i) (roots i) (late i) (hi i) (o i)) (pos : ∀ i, Nonnegative (vs i) (w i)) :
    Calc n s (fun i => Branch.both (vs i) (roots i) (late i) (hi i) (o i) (w i)) := by
  obtain ⟨tr,price⟩ := base.compute data r root cost (fun i => (q i).first)
    (fun i => (q i).eligible (q i).root) pos
  have paths := base.links data price
  have fare := base.spanCost price paths
  have cmp (i) := nonneg_links (computed (q i).first ((q i).eligible (q i).root) (pos i)).1.sign
    (q i).scope
  have high := base.layer x t root fare (fun i => (q i).selected) (fun i => (q i).root) cmp
  have actual := base.expandLinks paths high
  exact base.liftBack data r t tr ((data.freeEdges price).append actual)

end OnlineRTSP.Bit

namespace OnlineRTSP.Branch
open Bit Stack Network

structure Message where
  n : Nat
  vertices : List (Site n)
  roots : List (Site n)
  late : List (Site n)
  high : List (Site n)
  permanent : Site n
  weight : Edge (Site n) → Rat
  input : Request vertices roots late high permanent
  distinct : vertices.Nodup
  legal : Nonnegative vertices weight

def Message.wire (p : Message) :=
  (List.replicate p.n (),p.vertices,p.roots,p.late,p.high,p.permanent,
    Stored.save (Network.complete (sites p.n)) p.weight)

def Message.output (p : Message) := both p.vertices p.roots p.late p.high p.permanent p.weight

def Message.length (p : Message) := Bit.width p.wire
def Message.source (p : Message) := encode p.wire

theorem graph_code : Calc Message.length Message.source Message.output := by
  have a : Calc Message.length Message.source Message.wire := Calc.identity _
  have k : Unary Message.length Message.source Message.n := a.fst.use
  have r := a.snd.snd.snd
  have price := k.pool.graph.lookup (f:=Message.weight) r.snd.snd.snd (a.code.const (0:Rat)).calc
  exact k.pool.both a.snd.fst a.snd.snd.fst r.fst r.snd.fst r.snd.snd.fst price
    Message.input Message.legal

theorem dual_machine :
    ∃ (vm : Machine) (q : Poly), ∀ p : Message,
      (∃ k, vm.Sends (pack p.source) k (pack (encode p.output)) ∧ k ≤ q.atN (pack p.source).length) ∧
      Delivered p.vertices p.roots p.late p.high p.output ∧
      ∀ F, Reference p.vertices p.roots p.late p.high F →
        sumOn p.output p.weight ≤ sumOn (carried F) p.weight := by
  obtain ⟨vm,q,run⟩ := graph_code.machine
  exact ⟨vm,q,fun p => ⟨run p,two_levels p.distinct p.input p.legal⟩⟩

end OnlineRTSP.Branch
