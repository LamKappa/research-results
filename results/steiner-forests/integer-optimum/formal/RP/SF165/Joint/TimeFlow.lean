import RP.SF165.Joint.Tally
import RP.SF165.Rate.TimeAction
import RP.SF167.FlowExec
namespace Tempo.Joint
noncomputable section
open Finset QCode R65.Smooth R65.Rate
open scoped Classical
variable {I J : Type} {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
  {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,QCode (X i)]
  {M : ∀ i,Market (X i)} {w : ∀ i,Key (X i) → ℚ} {u : ∀ i,X i}
  {B : ∀ i,Finset (Key (X i))}


theorem Ready.sumKnown {A : Type} (S : Finset A) (f : I → A → ℚ)
    (ha : ∀ a,Ready m x (fun i => f i a)) :
    Ready m x (fun i => ∑ a ∈ S,f i a) := by
  induction S using Finset.induction_on with
  | empty => exact (Ready.fixed m x (0:ℚ)).change fun _ => sum_empty.symm
  | @insert a s hn ih =>
    exact ((ha a).add ih).change fun _ => (sum_insert hn).symm

theorem Ready.averageKnown (n : ℕ) (f : I → ℕ → ℚ) (ha : ∀ j,Ready m x (fun i => f i j)) :
    Ready m x (fun i => avg n (f i)) :=
  (Ready.sumKnown (Finset.range n) f ha).div (Ready.fixed _ _ (n:ℚ))

structure FastMarket (m : I → Scale) (x : I → Word) (M : ∀ i,Market (X i)) : Prop where
  network : SupportGraph m x (fun i => (M i).arc)
  price : CanCall m x (fun i => (M i).s)
  miss : CanCall m x (fun i => (M i).miss)
  flag : CanCall m x (fun i => (M i).pr)
  ratio : CanCall m x (fun i => (M i).f)
  duration : CanCall m x (fun i => (M i).y)

namespace FastMarket
variable (h : FastMarket m x M)
include h

omit [∀ i,DecidableEq (X i)] in
theorem via (r : Refines m x y j) : FastMarket (m ∘ j) y (fun i => M (j i)) :=
  ⟨h.network.via r,h.price.via r,h.miss.via r,h.flag.via r,h.ratio.via r,h.duration.via r⟩

theorem grid : SupportGraph m x (fun i => (M i).chain) := by
  refine ⟨h.network.vertices.pairSpace (Ready.fixed _ _ (univ: Finset Bool)),?_⟩
  intro J j y r u v hu hv
  exact (hu.proj2.eq (Ready.fixed _ _ false)).and
    ((hv.proj2.eq (Ready.fixed _ _ true)).and (h.network.query r _ _ hu.proj1 hv.proj1))

theorem playNow (hw : Ready m x w) (k : ℕ) :
    Ready m x (fun i => play (M i).chain (M i).mass (w i) k) := by
  have ha := h.grid
  apply ha.execute
  apply ha.vertices.table
  intro J j y r u hu
  have h₁ := (hw.function ha.vertices) r u hu
  exact (h.duration r _ hu.proj1).mul (h₁.subRat (Ready.fixed _ _ (10*(k:ℚ))))

theorem belief (hw : Ready m x w) : CanCall m x (fun i => (M i).belief (w i)) := by
  intro J j y r a ha
  apply Ready.averageKnown
  intro k
  exact (ha.setMem ((h.playNow hw k).via r)).ite (Ready.fixed _ _ (1:ℚ)) (Ready.fixed _ _ (0:ℚ))

theorem answer (hw : Ready m x w) (hu : Ready m x u) (k : Index) :
    Ready m x (fun i => (M i).answer (w i) (u i) k) :=
  Ready.rateProb ((h.belief hw).atValue (hu.zip (Ready.fixed _ _ false)))
    ((h.belief hw).atValue (hu.zip (Ready.fixed _ _ true))) k

end FastMarket
end
end Tempo.Joint
