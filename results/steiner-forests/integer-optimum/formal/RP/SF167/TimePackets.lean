import RP.SF167.TimePages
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

open R67.Parcel
structure MenuWord (m : Scale) (x : I → Word) (b : ∀ i,ListOf (D i)) : Prop where
  openRows : Ready m x (fun i => (b i).enabled)
  packet : CanCall m x (fun i => (b i).packet)

omit [∀ i,DecidableEq (D i)] in
theorem MenuWord.via {b : ∀ i,ListOf (D i)} (hb : MenuWord m x b) (r : Refines m x y j) :
    MenuWord m y (fun i => b (j i)) :=
  ⟨hb.openRows.via r,hb.packet.via r⟩

theorem reserve (m : Scale) (x : I → Word) : Ready m x (fun _ => (univ:Finset R67.Width)) :=
  Ready.fixed ..

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem Ready.choosePack {S : ∀ i,Finset (D i)} (hs : Ready m x S) (hd : Ready m x d) :
    Ready m x (fun i => Parcel.choose (d i) (S i)) := by
  apply (reserve m x).table
  intro J j y r a ha
  have ht := hs.serial.via r
  exact (ht.getOpt ha.value).fromOption (ht.headOpt.fromOption (hd.via r))

omit [(i : I) → Fintype (D i)] in
theorem Ready.contents {q : ∀ i,Pouch (D i)} (hq : Ready m x q) :
    Ready m x (fun i => (q i).items) :=
  (reserve m x).image q fun r _ ha _ => (reserve _ _).readTable (hq.via r) ha

namespace Public
abbrev family (g : Net V₀ E₀ D₀) [Fintype D₀] [DecidableEq D₀]
    [Fintype V₀] [DecidableEq V₀] [DecidableEq E₀]
    (P : Finset E₀) (h : History E₀) (n : ℕ) :=
  Tickets.replicas (Badge.displayed g P h n) (Parcel.sourceRights g P h)

theorem cols (hh : Public m x g P h) (n : ℕ) :
    CanCall m x (fun i => Tickets.col (family (g i) (P i) (h i) n) Prod.snd) := by
  intro J j y r d hd
  apply ((hh.copies periods n).via r).keep
  intro K k w q a ha _
  have ht := hh.graph.names.via (r.comp q)
  exact (ht.readTable ha.proj2 (hd.via q)).ne (Ready.fixed _ _ 0)

theorem menus (hh : Public m x g P h) (n : ℕ) :
    Paged m x (fun i => sheets (g i) (P i) (h i) n) :=
  (hh.copies periods n).namedPages (r:=fun _ => Prod.snd)
    hh.graph.names (hh.cols n) _ _

variable {z : ∀ i,Tickets.Page (Mask (D i)) (D i)}
    {v : ∀ i,Mask (D i)} {b : ∀ i,ListOf (D i)}

theorem short (hh : Public m x g P h) (n : ℕ) (hz : Offers m x z) (hv : Ready m x v) :
    Ready m x (fun i => shortlist (g i) (P i) (h i) n (z i) (v i)) := by
  apply (hh.rights periods hv).biUnion
  intro J j y r w hw _
  have he : Offers m y (fun i => z (j i)) := ⟨hz.1.via r,hz.2.via r⟩
  exact (hh.graph.names.via r).channel he ((hh.cols n).via r) ((hv.via r).zip hw)

theorem display (hh : Public m x g P h) (n : ℕ) (hz : Offers m x z) (hd : Ready m x d) :
    MenuWord m x (fun i => Parcel.display (g i) (P i) (h i) n (z i) (d i)) := by
  constructor
  · refine ((hh.shown n).keep (fun i a => ∀ w ∈ Parcel.sourceRights (g i) (P i) (h i) a,
        (a,w) ∈ (z i).kept) ?_).change ?_
    swap
    · intro i
      ext b
      simp only [Parcel.display,Parcel.filterPairs,mem_filter]
    intro J j y r a ha _
    exact ((hh.via r).rights periods ha).forAll _ (fun q _ hb _ =>
      ((ha.via q).zip hb).setMem (hz.1.via (r.comp q)))
  intro J j y r a ha
  have he : Offers m y (fun i => z (j i)) := ⟨hz.1.via r,hz.2.via r⟩
  exact ((hh.via r).short n he ha).choosePack (hd.via r)

theorem primary (hh : Public m x g P h) (hb : MenuWord m x b) :
    MenuWord m x (fun i => (b i).primary (g i) (P i) (h i)) := by
  constructor
  · exact hb.openRows.keep _ fun r _ ha _ =>
      (Ready.fixed _ _ 1).ratLt ((hh.via r).fraction ha)
  intro J j y r a ha
  have hq := (reserve m y).readTable (hb.packet r a ha) (Ready.fixed _ _ center)
  exact (reserve m y).table fun ⦃_ _ _⦄ t _ _ => hq.via t
end Public
end Tempo
