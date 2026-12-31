import RP.SF165.Supply.Roster
import RP.SF165.Supply.RankTime

/-! The C21 roster is computed on the ordinary public history. Both
eligibility and all possible replacement endpoints are public. -/
namespace R65.Supply.Cost
open Tempo (Scale Word)
open Tempo.Joint
open scoped Classical
noncomputable section
open QCode Finset
open R67 hiding Width Pouch center
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

structure ListWord (m : I → Scale) (x : I → Word) (b : ∀ i,ListOf (D i)) : Prop where
  openRows : Ready m x (fun i => (b i).enabled)
  packet : CanCall m x (fun i => (b i).packet)
omit [∀ i,DecidableEq (D i)] in
theorem ListWord.via {b : ∀ i,ListOf (D i)} (hb : ListWord m x b) (r : Refines m x y j) :
    ListWord (m ∘ j) y (fun i => b (j i)) :=
  ⟨hb.openRows.via r,hb.packet.via r⟩

theorem rosterIndices (m : I → Scale) (x : I → Word) : Ready m x (fun _ => (univ:Finset Width)) :=
  Ready.fixed ..
omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem choosePack {S : ∀ i,Finset (D i)} (hs : Ready m x S) (hd : Ready m x d) :
    Ready m x (fun i => R65.Supply.choose (d i) (S i)) := by
  apply (rosterIndices m x).table
  intro J j y r a ha
  have ht := hs.serial.via r
  exact (ht.getOpt ha.value).fromOption (ht.headOpt.fromOption (hd.via r))
omit [(i : I) → Fintype (D i)] in
theorem contents {q : ∀ i,Pouch (D i)} (hq : Ready m x q) :
    Ready m x (fun i => (q i).items) :=
  (rosterIndices m x).image q fun r _ ha _ => (rosterIndices _ _).readTable (hq.via r) ha


theorem cols (hh : Public m x g P h) (n : ℕ) :
    CanCall m x (fun i => Tickets.col (Tickets.replicas (Badge.displayed (g i) (P i) (h i) n) (sourceRights (g i) (P i) (h i))) Prod.snd) := by
  intro J j y r d hd
  apply ((hh.copies Grades.visits n).via r).keep
  intro K k w q a ha _
  have ht := hh.graph.names.via (r.comp q)
  exact (ht.readTable ha.proj2 (hd.via q)).ne (Ready.fixed _ _ 0)

theorem menus (hh : Public m x g P h) (n : ℕ) :
    Paged m x (fun i => sheets (g i) (P i) (h i) n) :=
  (hh.copies Grades.visits n).namedPages (r:=fun _ => Prod.snd)
    hh.graph.names (cols hh n) _ _
variable {z : ∀ i,Tickets.Page (Mask (D i)) (D i)}
    {v : ∀ i,Mask (D i)} {b : ∀ i,ListOf (D i)}

theorem short (hh : Public m x g P h) (n : ℕ) (hz : Offers m x z) (hv : Ready m x v) :
    Ready m x (fun i => shortlist (g i) (P i) (h i) n (z i) (v i)) := by
  apply (hh.rights Grades.visits hv).biUnion
  intro J j y r w hw _
  have he : Offers (m ∘ j) y (fun i => z (j i)) := ⟨hz.1.via r,hz.2.via r⟩
  exact (hh.graph.names.via r).channel he ((cols hh n).via r) ((hv.via r).zip hw)

theorem display (hh : Public m x g P h) (n : ℕ) (hz : Offers m x z) (hd : Ready m x d) :
    ListWord m x (fun i => R65.Supply.display (g i) (P i) (h i) n (z i) (d i)) := by
  constructor
  · refine ((hh.shown n).keep (fun i a => ∀ w ∈ sourceRights (g i) (P i) (h i) a,
        (a,w) ∈ (z i).kept) ?_).change ?_
    swap
    · intro i
      ext b
      simp only [R65.Supply.display,Parcel.filterPairs,mem_filter]
    intro J j y r a ha _
    exact ((hh.via r).rights Grades.visits ha).forAll _ (fun q _ hb _ =>
      ((ha.via q).zip hb).setMem (hz.1.via (r.comp q)))
  intro J j y r a ha
  have he : Offers (m ∘ j) y (fun i => z (j i)) := ⟨hz.1.via r,hz.2.via r⟩
  exact choosePack (short (hh.via r) n he ha) (hd.via r)

theorem primary (hh : Public m x g P h) (hb : ListWord m x b) :
    ListWord m x (fun i => (b i).primary (g i) (P i) (h i)) := by
  constructor
  · exact hb.openRows.keep _ fun r _ ha _ =>
      (Ready.fixed _ _ 1).ratLt ((hh.via r).fraction ha)
  intro J j y r a ha
  have hq := (rosterIndices _ y).readTable (hb.packet r a ha) (Ready.fixed _ _ center)
  exact (rosterIndices _ y).table fun ⦃_ _ _⦄ t _ _ => hq.via t

theorem portList (hh : Public m x g P h) (hb : ListWord m x b) (hu : Ready m x v) :
    Ready m x (fun i => ports (g i) (P i) (h i) (b i) (v i)) := by
  have ht := contents (hb.packet.atValue hu)
  have hw := hh.graph.names.keep (fun i d => v i d ≠ 0)
    fun r _ hd _ => ((hh.graph.names.via r).readTable (hu.via r) hd).ne (Ready.fixed _ _ 0)
  exact ht.union ((hh.preferred hu).flag.ite hw (Ready.vac ..))

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (E i)] in
theorem endpoint (hg : Given m x g) (hd : Ready m x d) (t : Bool) :
    Ready m x (fun i => explicitEnd (g i) (d i) t) := by
  cases t
  · exact (hg.ask.atValue hd).proj1
  · exact (hg.ask.atValue hd).proj2

theorem near (hh : Public m x g P h) (hb : ListWord m x b)
    (hu : Ready m x v) {r : I → ℚ} (hr : Ready m x r) :
    Judge m x (fun i => certify (g i) (P i) (h i) (b i) (v i) (r i)) := by
  have ht := portList hh hb hu
  apply ht.forAll
  intro J j y a d hd _
  apply (ht.via a).forAll
  intro K k w q e he _
  apply Judge.allFixed
  intro l
  apply Judge.allFixed
  intro n
  have hj := a.comp q
  have hg := hh.graph.via hj
  exact (hg.prepay (hh.prior.via hj)).near (endpoint hg (hd.via q) l)
    (endpoint hg he n) (hr.via hj)

theorem actual (hh : Public m x g P h) (hz : Offers m x z) (hd : Ready m x d) (j : ℕ) :
    ListWord m x (fun i => realList (g i) (P i) (h i) j (d i) (z i)) := by
  have hk := display hh (Grades.indexAt j) hz hd
  refine ⟨?_,hk.packet⟩
  exact hk.openRows.keep _ (fun r _ hu _ =>
    near (hh.via r) (hk.via r) hu
      ((Ready.fixed _ _ (Grades.limitAt (Grades.indexAt j):ℚ)).mul
        ((hh.via r).exposure hu)))

end
end R65.Supply.Cost
