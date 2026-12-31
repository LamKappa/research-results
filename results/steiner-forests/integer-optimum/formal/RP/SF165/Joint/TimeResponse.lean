import RP.SF165.Joint.TimeFlow
namespace Tempo.Joint
noncomputable section
open Finset QCode R65.Smooth R65.Rate
open scoped Classical
variable {I J : Type} {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
  {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,QCode (X i)]
  {M : ∀ i,Market (X i)} {w : ∀ i,Key (X i) → ℚ} {u : ∀ i,X i}
  {B : ∀ i,Finset (Key (X i))}

namespace FastMarket
variable (h : FastMarket m x M)
include h

theorem actions (A : Atlas) (hw : Ready m x w) (hu : Ready m x u) :
    Ready m x (fun i => (M i).leftD A ((M i).answer (w i)) (u i)) ∧
    Ready m x (fun i => (M i).rightD A ((M i).answer (w i)) (u i)) := by
  have pr := h.flag.atValue hu
  have ps := h.price.atValue hu
  have pf := h.ratio.atValue hu
  have pm := h.miss.atValue hu
  constructor
  · unfold Market.leftD Market.mix mean
    apply Ready.sumKnown
    intro k
    exact (h.answer hw hu k).mul ((Ready.rateN A pr ps pf pm k).subRat (Ready.rateK A pr ps pf pm k))
  · unfold Market.rightD Market.mix mean
    apply Ready.sumKnown
    intro k
    exact (h.answer hw hu k).mul ((Ready.rateD A pr ps pf pm k).subRat (Ready.rateN A pr ps pf pm k))

theorem book (A : Atlas) (j : ℕ) : Ready m x (fun i => (M i).book A j) := by
  have main := h.grid.vertices
  induction j with
  | zero =>
    apply main.table
    intro J f y r u hu
    exact Ready.fixed _ _ (0:ℚ)
  | succ j ih =>
    apply main.table
    intro J f y r u hu
    have he := (h.via r).actions A (ih.via r) hu.proj1
    have hv := (hu.proj2.eq (Ready.fixed _ _ true)).ite he.2 he.1
    exact ((ih.function main) r u hu).add hv

theorem reply (A : Atlas) (hu : Ready m x u) (k : Index) :
    Ready m x (fun i => (M i).reply A (u i) k) := by
  apply Ready.averageKnown
  intro j
  exact h.answer (h.book A j) hu k

theorem rates (A : Atlas) :
    CanCall m x (fun i a => (M i).mix A ((M i).reply A) a (fun v => v.v)) ∧
    CanCall m x (fun i a => (M i).mix A ((M i).reply A) a (fun v => v.vt)) := by
  constructor
  · intro J j y r a ha
    simp only [Market.mix,mean]
    apply Ready.sumKnown
    intro k
    exact ((h.via r).reply A ha k).mul (Ready.rateV A (h.flag r _ ha) (h.price r _ ha)
      (h.ratio r _ ha) (h.miss r _ ha) k)
  · intro J j y r a ha
    simp only [Market.mix,mean]
    apply Ready.sumKnown
    intro k
    exact ((h.via r).reply A ha k).mul (Ready.rateT A (h.flag r _ ha) (h.price r _ ha)
      (h.ratio r _ ha) (h.miss r _ ha) k)

end FastMarket
end
end Tempo.Joint
