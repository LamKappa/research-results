import RP.Tempo.Corners
namespace Tempo
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R85.Pack R85.Orders R85.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem Given.pairing (hg : Given m x g) (hs : Ready m x σ) (hu : Ready m x η) :
    Ready m x (fun i => R85.pair (σ i) (η i)) := by
  have he := hg.names.serial.map (fun i d => σ i d * η i d)
    (fun r _ hd _ =>
      ((hg.names.via r).readTable (hs.via r) hd).timesBit
        ((hg.names.via r).readTable (hu.via r) hd))
  exact he.sumBits.change fun _ => serial_sum ..

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem Given.sees (hg : Given m x g) (hs : Ready m x σ) (hb : Ready m x b₀) :
    Judge m x (fun i => (b₀ i).seen (σ i)) :=
  hb.bidFields.proj2.proj1.anyOf _ (fun ⦃_ _ _⦄ r _ hv _ =>
    ((hg.via r).pairing (hs.via r) hv).ne (Ready.fixed _ _ 0))

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.coordinates (hm : Ready m x M) :
    Ready m x (fun i => (univ:Finset (Slot × Fin (M i).count))) :=
  (Ready.fixed m x (univ:Finset Slot)).universeProd hm.papers.ids

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.slotList (hm : Ready m x M) (hs : Ready m x σ) :
    Ready m x (fun i => slotsOf (M i).bid (σ i)) :=
  hm.coordinates.keep _ fun r _ ht _ =>
    (hs.via r).setMem (hm.bidAt r _ ht.proj2).bidFields.proj2.proj2

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.share (hm : Ready m x M) (hs : Ready m x σ) :
    Ready m x (fun i => Bid.fraction (M i).bid (M i).mass (σ i)) := by
  apply hm.papers.ids.setSum
  intro J j y r a ha _
  have ht := (hm.bidAt r a ha).bidFields
  exact ((hs.via r).setMem ht.proj2.proj2).ite (hm.massAt r a ha) (Ready.fixed ..)

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.risk (hm : Ready m x M) (hs : Ready m x σ) (hz : Ready m x z) :
    Ready m x (fun i => Pack.risk (M i).bid (M i).mass (σ i) (z i)) := by
  have ht := hm.slotList hs
  have he := hz.function hm.coordinates
  have hs' := ht.setSum z (fun r a ha _ => he r a ha)
  have hw := ht.setSum (fun i a => z i a * (1-z i a)) (fun r a ha _ =>
    let h := he r a ha
    h.mul ((Ready.fixed _ _ 1).subRat h))
  exact (((hm.share hs).subRat ((Ready.fixed _ _ R85.unit).mul hs')).power 2).add
    ((Ready.fixed _ _ (R85.unit^2)).mul hw)

theorem Public.collision (hh : Public m x g P h) (hm : Ready m x M)
    (hu : Ready m x u) (hv : Ready m x v) :
    Ready m x (fun i => Bid.collision (M i).bid ((g i).publicTime (P i) (h i)) (u i) (v i)) := by
  have ht := hm.bidAt.atValue hv
  apply (hv.eq hu).ite (Ready.fixed m x (0:ℚ))
  apply (hm.bidAt.atValue hu).bidFields.proj2.proj2.setSum
  intro J j y r z hz _
  exact ((hh.graph.via r).sees hz (ht.via r)).ite ((hh.via r).exposure hz) (Ready.fixed ..)
end Tempo
