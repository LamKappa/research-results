import ST.StaticTime
/-! Static templates are compiled by induction on their fixed list.
The program enumerates placements on the actual graph. -/
namespace ST.Time
open KSum BT

variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (V i)] {g : ∀ i, Problem (V i) (E i)}
    {Q : Type} [DecidableEq Q] [Fintype Q] [Enc Q] {f : ∀ i, Q → V i}

namespace Known

omit [∀ i, DecidableEq (E i)] in
theorem allow (d : Known Γ g) (x : Item Q) (hf : Fast Γ f) :
    Fast Γ (fun i => decide ((g i).allow x (f i))) := by
  have a := (Fast.const x.ports).image f (fun u _ hv _ => (hf.via u).lookup hv)
  have b := (links x hf).card.eq (Fast.const x.current.used.card)
  have c := (Fast.const x.sheet.rows).setAll
    (fun i y => (g i).available (Problem.row x (f i) y) = true)
    (fun u y hy _ => by
      have e := endpoints ((Fast.const x.physical.ends).lookup hy) (hf.via u)
      exact ((d.via u).shortest e).isSome.congr (fun _ => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];rfl)))
  apply ((a.subset d.ts.toFinset).band (b.band c)).congr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rfl

theorem offers (d : Known Γ g) (p : Q) (x : Item Q) :
    Fast Γ (fun i => (g i).offers x) := by
  have domains := all d.dom p
  have good := domains.setFilter (fun i => (g i).allow x) (fun u _ h _ => (d.via u).allow x h)
  exact good.image (fun i => (g i).project x) (fun u _ h _ => (d.via u).project x h)

theorem listOffers (d : Known Γ g) (p : Q) (l : List (Item Q)) :
    Fast Γ (fun i => (g i).listOffers l) := by
  induction l with
  | nil => exact Fast.emptySet
  | cons x _ ih => exact (d.offers p x).union ih

theorem menu (d : Known Γ g) (p : Q) :
    Fast Γ (fun i => (g i).menu Q) := d.listOffers p (templates Q)

theorem initial (d : Known Γ g) : Fast Γ (fun i => (g i).initial) := by
  have l := (MoveTime.initial d.graph d.es d.dom d.ts (Fast.const 1)).fst.toFinset
  apply l.image (fun i => (g i).pairBuy)
  intro Δ u j hj _
  have t := (d.via u).path hj
  exact hj.setSingleton.pair (t.snd.toFinset.pair (t.fst.pair t.fst))
end Known

variable {s t : ∀ i, State (V i) (E i)}
omit [∀ i, Fintype (V i)] in
theorem neighbors (hs : Fast Γ s) (ht : Fast Γ t) (n : ℕ) :
    Fast Γ (fun i => Structure.neighbors (s i) (t i) n) := by
  have a := smallSets ht n
  have b := smallSets hs (n+1)
  exact a.biUnion _ (fun u _ hr _ => (b.via u).image _
    (fun w _ hv _ => (((ht.via u).sdiff hr).via w).union hv))

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (E i)] in
theorem edges (hs : Fast Γ s) :
    Fast Γ (fun i => Structure.edges (s i)) := hs.biUnion _ (fun _ _ hx _ => hx.fst)

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem opened (hs : Fast Γ s) :
    Fast Γ (fun i => Structure.opened (s i)) := hs.biUnion _ (fun _ _ hx _ => hx.snd.fst)

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] in
theorem energy (hs : Fast Γ s) : Fast Γ (fun i => Structure.energy (s i)) :=
  hs.sum (fun _ x => x.2.2.1) (fun _ _ hx _ => hx.snd.snd.fst)

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] in
theorem billed (hs : Fast Γ s) : Fast Γ (fun i => Structure.bill (s i)) :=
  hs.sum (fun _ x => x.2.2.2) (fun _ _ hx _ => hx.snd.snd.snd)

omit [∀ i, Fintype (V i)] in
theorem check {T : ∀ i, Finset (V i)} (ht : Fast Γ T) (hs : Fast Γ s) :
    Fast Γ (fun i => Structure.check (T i) (s i)) := by
  have a := hs.setAll (fun i x => ∀ y∈s i, x=y ∨ Disjoint x.1 y.1)
    (fun u x hx _ => (hs.via u).setAll _
      (fun w y hy _ => (((hx.via w).eq hy).bor ((hx.fst.via w).disjoint hy.fst)).congr
        (fun _ => by simp)))
  have j := edges hs
  have b := j.card.eq (ht.card.nsub (Fast.const 1))
  have c := (MoveTime.count (GraphData.pairsZero Γ V) ht j.setList).eq (Fast.const 1)
  exact (a.band b).band c
end ST.Time
