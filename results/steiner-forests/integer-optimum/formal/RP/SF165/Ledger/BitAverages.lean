import RP.SF165.Ledger.BitBoard
import RP.SF165.Ledger.Averages
import RP.SF167.BoardLevels

namespace R65.Ledger.Cost
open Tempo (Scale Word)
open Tempo.Joint
open scoped Classical
noncomputable section
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)} {h : ∀ i,History (E i)}
    {b : ∀ i,Supply.ListOf (D i)} {u v : ∀ i,Mask (D i)} {d : ∀ i,D i}
    {s : ∀ i,Mask (D i) → ℚ}
variable (hh : Tempo.Joint.Public m x g P h)
include hh

theorem respondWord (A : Rate.Atlas) (hb : Supply.Cost.ListWord m x b)
    (hs : CanCall m x s) (hu : Ready m x u) :
    Ready m x (fun i => respond A (g i) (P i) (h i) (b i) (s i) (u i)) := by
  apply (hu.setMem hh.labels).branch
  · intro J j y r he
    have hv : Ready (m ∘ j) y (fun i => (⟨u (j i),he i⟩ :
        Row (g (j i)) (P (j i)) (h (j i)))) := hu.via r
    apply (((link hh hb hs).rates A).1 r _ hv).change
    intro i
    rw [respond,dite_eq_left (he i)]
  · intro J j y r he
    apply (Ready.fixed _ _ (0:ℚ)).change
    intro i
    rw [respond,dite_eq_right (he i)]

theorem answer (A : Rate.Atlas) (hd : Ready m x d) (hs : CanCall m x s) :
    CanCall m x (fun i => level A (g i) (P i) (h i) (d i) (s i)) := by
  intro J j y r u hu
  unfold level Supply.across
  apply Ready.finiteMean
  intro n _
  have hx := Supply.Cost.menus (hh.via r) (Supply.Grades.indexAt n)
  apply hx.enum.pageMean
  intro K k w r' z hz
  have hb := Supply.Cost.actual ((hh.via r).via r') (hx.point r' z hz) (hd.via (r.comp r')) n
  exact respondWord ((hh.via r).via r') A hb (hs.via (r.comp r')) (hu.via r')

end
end R65.Ledger.Cost
