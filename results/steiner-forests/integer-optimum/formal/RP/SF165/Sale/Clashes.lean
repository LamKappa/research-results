/- C21 adaptation of RP/SF167/SyncSolve.lean, SHA-256 2c37cbd5a19ca07064d4a23b2b81efc6faa12f0ebfaa08ce06c7b8c547f3c2cf. -/
import RP.SF165.Sale.Sparse
import RP.SF167.SyncSolve
/-! Clashes -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Net
open R65.Sale.Pack
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → R65.Sale.Slot}
    {z : ∀ i,R65.Sale.Pack.Table (Fin (M i).count)} {c : I → ℚ}
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.coordinates65 (hm : Ready m x M) :
    Ready m x (fun i => (univ:Finset (R65.Sale.Slot × Fin (M i).count))) :=
  (Ready.fixed m x (univ:Finset R65.Sale.Slot)).universeProd hm.papers.ids
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.slotList65 (hm : Ready m x M) (hs : Ready m x σ) :
    Ready m x (fun i => slotsOf (M i).bid (σ i)) :=
  hm.coordinates65.keep _ fun r _ ht _ =>
    (hs.via r).setMem (hm.bidAt r _ ht.proj2).bidFields.proj2.proj2
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.risk65 (hm : Ready m x M) (hs : Ready m x σ) (hz : Ready m x z) :
    Ready m x (fun i => R65.Sale.Pack.risk (M i).bid (M i).mass (σ i) (z i)) := by
  have ht := hm.slotList65 hs
  have he := hz.function hm.coordinates65
  have hs' := ht.setSum z (fun r a ha _ => he r a ha)
  have hw := ht.setSum (fun i a => z i a * (1-z i a)) (fun r a ha _ =>
    let h := he r a ha
    h.mul ((Ready.fixed _ _ 1).subRat h))
  exact (((hm.share hs).subRat ((Ready.fixed _ _ R65.Sale.unit).mul hs')).power 2).add
    ((Ready.fixed _ _ (R65.Sale.unit^2)).mul hw)

theorem Public.collision65 (hh : Public m x g P h) (hm : Ready m x M)
    (hu : Ready m x u) (hv : Ready m x v) :
    Ready m x (fun i => Bid.collision (M i).bid (fun u => R65.Sale.refundCap*(g i).publicTime (P i) (h i) u) (u i) (v i)) := by
  have ht := hm.bidAt.atValue hv
  apply (hv.eq hu).ite (Ready.fixed m x (0:ℚ))
  apply (hm.bidAt.atValue hu).bidFields.proj2.proj2.setSum
  intro J j y r z hz _
  exact ((hh.graph.via r).sees hz (ht.via r)).ite ((Ready.fixed _ _ R65.Sale.refundCap).mul ((hh.via r).exposure hz)) (Ready.fixed ..)
end Tempo.Joint

