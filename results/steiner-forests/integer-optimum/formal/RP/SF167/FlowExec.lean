import RP.SF167.FlowData
namespace Tempo.Joint
open QCode Finset R67
open scoped Classical
noncomputable section
variable {I J : Type} {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
open R67.Closure
variable {A : I → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
    [∀ i,QCode (A i)] {u v : ∀ i,A i} {S : ∀ i, Finset (A i)}
    {s : ∀ i,Closure.State (A i)} {a : ∀ i,A i → A i → Prop} {w : ∀ i,A i → ℚ}


namespace SupportGraph
variable (G : SupportGraph m x a)
include G
theorem payment (hs : Ready m x s) (hu : Ready m x u) (hv : Ready m x v) :
    Ready m x (fun i => Closure.amount (a i) (s i) (u i) (v i)) := by
  have he := G.vertices.readTable hs.proj2.proj2 hu
  have hh := (G.vertices.pairSpace G.vertices).readTable hs.proj2.proj1 (hu.zip hv)
  exact (G.links hu hv).ite he (he.ratMin hh.negate)

theorem transport (hs : Ready m x s) (hu : Ready m x u) (hv : Ready m x v) {d : I → ℚ}
    (hd : Ready m x d) : Ready m x (fun i => send (s i) (u i) (v i) (d i)) := by
  let z := fun i => send (s i) (u i) (v i) (d i)
  have h := G.vertices.pairSpace G.vertices
  refine hs.proj1.zip ((h.table (f:=fun i => (z i).2.1) ?_).zip
      (G.vertices.table (f:=fun i => (z i).2.2) ?_))
  · intro J j y r e he
    have hl := (h.via r).readTable (hs.proj2.proj1.via r) he
    have ht := (he.eq ((hu.zip hv).via r)).indicator (hd.via r)
    have hr := (he.eq ((hv.zip hu).via r)).indicator (hd.via r)
    exact (hl.add ht).subRat hr
  intro J j y r e he
  have hl := (G.vertices.via r).readTable (hs.proj2.proj2.via r) he
  have ht := (he.eq (hu.via r)).indicator (hd.via r)
  have hr := (he.eq (hv.via r)).indicator (hd.via r)
  exact (hl.subRat ht).add hr

theorem source (hs : Ready m x s) : Ready m x fun i => (active (s i)).serial.head? := by
  have hu : Ready m x (fun i => active (s i)) := by
    apply G.vertices.keep
    intro J j y r u hu _
    have he := (G.vertices.via r).readTable (hs.proj2.proj2.via r) hu
    have hl := (G.vertices.via r).readTable (hs.proj1.via r) hu
    have hn := ((G.vertices.via r).totalCount.ready).addNat (Ready.fixed _ _ 1)
    exact ((Ready.fixed _ _ 0).ratLt he).and (hl.natLt hn)
  exact hu.serial.headOpt

theorem target (hs : Ready m x s) (hu : Ready m x u) :
    Ready m x fun i => (moves (a i) (s i) (u i)).serial.head? := by
  have hv : Ready m x (fun i => moves (a i) (s i) (u i)) := by
    apply G.vertices.keep
    intro J j y r v hv _
    have hl := (G.vertices.via r).readTable (hs.proj1.via r) hv
    have hr := (G.vertices.readTable hs.proj1 hu).via r
    exact ((G.residual hs).query r _ _ (hu.via r) hv).and (hl.natLt hr)
  exact hv.serial.headOpt

theorem atSource (hs : Ready m x s) (hu : Ready m x u) :
    Ready m x (fun i => action (a i) (s i) (u i) (moves (a i) (s i) (u i)).serial.head?) := by
  apply (G.target hs hu).byOption
  · intro J j y r he
    exact ((G.raise hs hu).via r).change fun i => by rw [he];rfl
  intro J j y r v hv he
  have hd := (G.via r).payment (hs.via r) (hu.via r) hv
  exact ((G.via r).transport (hs.via r) (hu.via r) hv hd).change fun i => by rw [he];rfl

theorem advance (hs : Ready m x s) :
    Ready m x (fun i => go (a i) (s i)) := by
  apply (G.source hs).byOption
  · intro J j y r he
    exact (hs.via r).change fun i => by rw [go,he]
  intro J j y r u hu he
  exact ((G.via r).atSource (hs.via r) hu).change fun i => by rw [go,he]

omit [(i : I) → DecidableEq (A i)] in
theorem length : Meter m x fun i => Closure.limit (A i)+1 := by
  have hn := G.vertices.totalCount
  have one := Meter.fixed m x 1
  have hq := hn.mul (hn.add one)
  have ht := (hq.mul (hq.add one)).add hq
  exact ((hq.mul (ht.add one)).add ht).add one

theorem execute (hw : Ready m x w) :
    Ready m x fun i => Closure.result (a i) (w i) := by
  obtain ⟨d,hd,he⟩ := hw.rates
  let t := fun i => Closure.limit (A i)+1
  have hx : Small (fun i => (m i).size (x i)) (fun i => ((d i).grow (3*t i)).bits) :=
    hd.add ((Small.const _ 2).mul ((Small.const _ 3).mul G.length.small))
  have hu := Capped.chart hx
  have ht := Capped.table G.vertices (Capped.nat (G.vertices.totalCount.add (Meter.fixed _ _ 1)).small)
  have hs : Capped m x (fun i => Closure.controlled ((d i).grow (3*t i)) (m i) (X:=A i)) :=
    ht.pair ((Capped.table (G.vertices.pairSpace G.vertices) hu).pair (Capped.table G.vertices hu))
  apply G.reachable
  exact hs.cycle (f:=fun i => go (a i)) G.length (G.origin hw)
    (fun i _ hn => walk_bound (he i) (a i) hn) (fun r _ h _ => (G.via r).advance h)
end SupportGraph

end
end Tempo.Joint
