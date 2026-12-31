import RP.SF167.TimePeel
namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}

open R67.ForestDP Wood
variable {ns : ∀ i,List (Leaf (V i) (E i))} {z : ∀ i,Leaf (V i) (E i)}
    {fp : ∀ i,ForestDP.Input (V i) (E i) ℚ} {vs : ∀ i,List (V i)}
    {s : ∀ i,V i → V i} {other : ∀ i,List (E i)}


structure PeelTime (m : Scale) (x : I → Word)
    (fp : ∀ i,ForestDP.Input (V i) (E i) ℚ) : Prop where
  vertices : Ready m x (fun i => (univ:Finset (V i)))
  range : Ready m x (fun i => (univ:Finset (E i)))
  valid : ∀ i,ForestDP.Valid (fp i)
  edge : CanCall m x (fun i => (fp i).ends)
  allowed : CanCall m x (fun i => (fp i).allowed)
  costs : CanCall m x (fun i => (fp i).pairCost)

namespace PeelTime
variable (h₀ : PeelTime m x fp)
include h₀

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem via (r : Refines m x y j) :
    PeelTime m y (fun i => fp (j i)) :=
  ⟨h₀.vertices.via r,h₀.range.via r,fun _ => h₀.valid _,h₀.edge.via r,
    h₀.allowed.via r,h₀.costs.via r⟩

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem chart :
    ∃ c : I → Chart,Small (fun i => m.size (x i)) (fun i => (c i).bits) ∧
    ∀ i e a b,(c i).accepts m ((fp i).pairCost e a b) := by
  have ht := h₀.range.table h₀.costs
  choose d hd he using fun i => Chart.common m (word (fp i).pairCost)
  exact ⟨d,ht.space.mono hd,fun i e a b => he i _
    (insideTable _ _ (insideTable _ _ (insideTable _ _ List.mem_cons_self)))⟩

omit [(i : I) → DecidableEq (E i)] in
theorem cell (hq : Ready m x q) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => q i (a i) (b i)) :=
  hq.cell h₀.vertices h₀.vertices ha hb

omit [(i : I) → DecidableEq (E i)] in
theorem path (hq : Ready m x q) (hz : Ready m x z) (ha : Ready m x a) :
    CanCall m x (fun i => ForestDP.fee (fp i) (q i) (z i) (a i)) := by
  have hx := hz.leafFields.proj1
  have hi := hz.leafFields.proj2.proj2
  have hc := h₀.costs.atValue hi
  have hh := (h₀.edge.atValue hi).proj1.eq hx
  intro J j y r b hb
  have hv := h₀.via r
  exact (hv.cell (hq.via r) (hx.via r) hb).add ((hh.via r).ite
    (hv.cell (hc.via r) hb (ha.via r)) (hv.cell (hc.via r) (ha.via r) hb))

omit [(i : I) → DecidableEq (E i)] in
theorem row (hq : Ready m x q) (hz : Ready m x z) (ha : Ready m x a) :
    Ready m x (fun i => ForestDP.row (fp i) (q i) (z i) (a i)) := by
  have hf := h₀.path hq hz ha
  have hx := hz.leafFields.proj1
  have hb := (h₀.allowed.atValue hx).cheapest hf hx
  exact hb.zip (hf.atValue hb)

omit [(i : I) → DecidableEq (E i)] in
theorem forward (hq : Ready m x q) (hz : Ready m x z) :
    Ready m x (fun i => Wood.forward (fp i) (z i) (q i)) := by
  apply h₀.vertices.square h₀.vertices
  intro J j y r a b ha hb
  have hp := h₀.via r
  have he := hp.row (hq.via r) (hz.via r) hb
  exact (hp.cell (hq.via r) ha hb).add
    ((ha.eq (hz.leafFields.proj2.proj1.via r)).ite he.proj2 (Ready.fixed ..))

omit [(i : I) → DecidableEq (E i)] in
theorem terminal (hq : Ready m x q) :
    Ready m x (fun i => Wood.terminal (fp i) (q i)) :=
  h₀.vertices.table fun ⦃_ _ _⦄ r _ ha =>
    (h₀.allowed r _ ha).cheapest
      (((h₀.vertices.via r).readTable (hq.via r) ha).function (h₀.vertices.via r)) ha

omit [(i : I) → DecidableEq (E i)] in
theorem recover (hq : Ready m x q) (hz : Ready m x z) (hs : Ready m x s) :
    Ready m x (fun i => Wood.recover (fp i) (z i,q i) (s i)) := by
  have hr := h₀.vertices.readTable hs hz.leafFields.proj2.proj1
  have ht := h₀.row hq hz hr
  exact h₀.vertices.table fun ⦃_ _ _⦄ r _ hv =>
    (hv.eq (hz.leafFields.proj1.via r)).ite (ht.proj1.via r)
      ((h₀.vertices.via r).readTable (hs.via r) hv)
end PeelTime
end Tempo
