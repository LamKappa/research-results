import RP.Tempo.Decisions
namespace Tempo
open Finset QCode Tickets

variable {I J : Type} {A : I → Type} [∀ i,QCode (A i)]
  {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
  {F : ∀ i,Fam (A i)} {C : ∀ i, Finset (A i)}
  {u : ∀ i, A i} {Z : ∀ i,Stage (A i)}

def Built (m : Scale) (x : I → Word) (Z : ∀ i,Stage (A i)) :=
  Ready m x (fun i => (Z i).held) ∧ CanCall m x (fun i => (Z i).bank)
def Offers (m : Scale) (x : I → Word) (t : ∀ i,Selection (A i)) :=
  Ready m x (fun i => (t i).kept) ∧ CanCall m x (fun i => (t i).tests)

theorem Built.via (h : Built m x Z) (r : Refines m x y j) :
    Built m y (fun i => Z (j i)) := ⟨h.1.via r,h.2.via r⟩

theorem Ready.pick (hf : Ready m x F) :
    Ready m x (fun i => Tickets.pick (F i)) :=
  hf.serial.headD (Ready.vac m x A)

variable [∀ i,DecidableEq (A i)]

namespace Built

theorem cores (h : Built m x Z) (k : ℕ) :
    Ready m x (fun i => (Z i).cores k) :=
  (h.1.biUnion (fun i => (Z i).bank) (fun r a ha _ => h.2 r a ha)).keep
    (fun _ s => s.Nonempty ∧ s.card ≤ k)
    (fun _ _ hs _ => hs.inhabited.and (hs.card.natLe (Ready.fixed _ _ k)))

theorem lifts (h : Built m x Z) (hf : Ready m x F) (hc : Ready m x C) :
    Ready m x (fun i => (Z i).lifts (F i) (C i)) := by
  apply Ready.pick
  apply hf.keep (fun i s => C i ⊆ s ∧ ∀ a ∈ s \ C i, a ∉ (Z i).held)
  intro J j y r s hs _
  exact ((hc.via r).sub hs).and ((hs.diff (hc.via r)).forAll _
    (fun t a ha _ => (ha.setMem (h.1.via (r.comp t))).neg))

theorem options (h : Built m x Z) (k : ℕ) (hc : Ready m x C) :
    Ready m x (fun i => (Z i).options k (C i)) :=
  (h.cores k).keep (fun i s => s ⊆ C i) (fun r _ hs _ => hs.sub (hc.via r))

theorem residual (h : Built m x Z) (k : ℕ) (hc : Ready m x C) :
    Ready m x (fun i => (Z i).residual k (C i)) :=
  hc.diff (h.options k hc).pick

theorem right (h : Built m x Z) (k : ℕ) (hf : Ready m x F) :
    Ready m x (fun i => (Z i).right (F i) k) :=
  (hf.keep (fun i s => ((Z i).options k s).Nonempty)
    fun r _ hs _ => ((h.via r).options k hs).inhabited).image
      (fun i => (Z i).residual k) fun r _ hs _ => (h.via r).residual k hs

theorem owner (h : Built m x Z) (k : ℕ) (hf : Ready m x F) (hc : Ready m x C) :
    Ready m x (fun i => (Z i).owner (F i) k (C i)) :=
  (hf.keep (fun i s => ((Z i).options k s).Nonempty ∧ (Z i).residual k s=C i)
    fun r _ hs _ => ((h.via r).options k hs).inhabited.and
      (((h.via r).residual k hs).eq (hc.via r))).pick

theorem direct (h : Built m x Z) (k : ℕ) (hf : Ready m x F) (hu : Ready m x u) :
    Ready m x (fun i => (Z i).direct (F i) k (u i)) :=
  hf.keep (fun i s => u i ∈ s ∧ ¬((Z i).options k s).Nonempty)
    fun r _ hs _ => ((hu.via r).setMem hs).and ((h.via r).options k hs).inhabited.neg

theorem merge (h : Built m x Z) (k : ℕ) (hf : Ready m x F)
    {t w : ∀ i,Selection (A i)} (ht : Offers m x t) (hw : Offers m x w) :
    Offers m x (fun i => Tickets.merge (Z i) (F i) k (t i) (w i)) := by
  refine ⟨(h.1.inter ht.1).inter hw.1,?_⟩
  intro J j y r a ha
  have hd := (h.via r).direct k (hf.via r) ha
  have hl := (ht.2 r a ha).image (fun i => (Z (j i)).lifts (F (j i)))
    fun q _ hs _ => (h.via (r.comp q)).lifts (hf.via (r.comp q)) hs
  have hr := (hw.2 r a ha).image (fun i => (Z (j i)).owner (F (j i)) k)
    fun q _ hs _ => (h.via (r.comp q)).owner k (hf.via (r.comp q)) hs
  exact (hd.union hl).union hr

end Built

theorem choose_words (hs : Ready m x C) (hf : Ready m x F)
    {v : ∀ i,A i → ℚ} (hv : CanCall m x v) (k d : ℕ) :
    Offers m x (fun i => Tickets.select (C i) (v i) k d (F i)) := by
  induction k generalizing d F with
  | zero =>
    simp only [Tickets.select]
    exact ⟨hs,by intro J j y r a ha;exact Ready.vac ..⟩
  | succ k ih =>
    let z := fun i => tabulate (C i) (F i) (k+1) (4*d) (v i)
    have hz : Built m x z := CanCall.tab hs hf hv _ _
    simp only [Tickets.select]
    exact hz.merge k hf (ih (hz.cores k) _) (ih (hz.right k hf) _)

end Tempo
