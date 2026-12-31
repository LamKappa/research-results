import RP.SF167.TimeLeaders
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


theorem Ready.onRight {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {j : ∀ i,A i ⊕ B i} (hj : Ready m x j) :
    Ready m x (fun i => (j i).isRight) := by
  apply hj.bySum
  · exact fun _ _ _ h => (Ready.fixed _ _ false).change fun i => by rw [h];rfl
  exact fun _ _ _ h => (Ready.fixed _ _ true).change fun i => by rw [h];rfl

omit [(i : I) → DecidableEq (D i)] in
theorem Given.overlay (hg : Given m x g) :
    Given m x (fun i => (g i).overlay) := by
  refine ⟨hg.points,hg.edges.universeSum (hg.points.universeProd hg.points),
    hg.names,?_,hg.ask,fun ⦃_ _ _⦄ _ _ _ => Ready.fixed _ _ 0,hg.codeV,?_⟩
  · intro J j y r u hu
    apply hu.bySum
    · exact fun s _ he hj => (hg.ends (r.comp s) _ he).change fun i => by rw [hj];rfl
    exact fun _ _ hv hj => hv.change fun i => by rw [hj];rfl
  intro i
  change @QCode.codeSum (E i) (V i × V i) (g i).data.codeE
    (@QCode.codePair (V i) (V i) (g i).data.codeV (g i).data.codeV)=_
  rw [hg.codeE,hg.codeV]

namespace Public
variable (hh : Public m x g P h)
include hh

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] in
theorem physical (hu : Ready m x id₁) :
    Ready m x (fun i => (g i).physicalFee (P i) (id₁ i)) := by
  apply hu.bySum
  · exact fun r _ he hj => ((hh.graph.prepay hh.prior).cost r _ he).change
      fun i => by rw [hj];rfl
  exact fun _ _ _ hj => (Ready.fixed _ _ (0:ℚ)).change fun i => by rw [hj];rfl

omit [(i : I) → DecidableEq (D i)] in
theorem virtual (hu : Ready m x id₁) :
    Ready m x (fun i => (g i).virtualFee (h i) (P i) (id₁ i)) := by
  apply hu.bySum
  · exact fun _ _ _ hj => (Ready.fixed _ _ (0:ℚ)).change fun i => by rw [hj];rfl
  exact fun r _ hv hj => ((Ready.fixed _ _ (2:ℚ)).mul
    ((hh.via r).waited hv.proj1 hv.proj2)).change fun i => by rw [hj];rfl

omit [(i : I) → DecidableEq (D i)] in
theorem scaled (hr : ∀ i,(g i).Roster (P i) (h i) (S i) (p i)) (n : ℕ) :
    Given m x (fun i => (g i).scaled (hr i) n) := by
  have ht := hh.graph.overlay
  refine ⟨ht.points,ht.edges,ht.names,ht.ends,ht.ask,?_,ht.codeV,ht.codeE⟩
  intro J j y r z hz
  have h' := hh.via r
  exact ((h'.physical hz).div (Ready.fixed _ _ (rateAt n))).add (h'.virtual hz)

omit [(i : I) → DecidableEq (D i)] in
theorem allowed (hp : Ready m x p) (hu : Ready m x id₁) :
    Judge m x (fun i => (g i).usable (P i) (h i) (p i) (id₁ i)) := by
  have he := hh.graph.overlay.ends.atValue hu
  have hs := hp.function hh.graph.points
  have hv := hh.virtual hu
  exact hu.onRight.flag.imp ((hh.graph.walk hh.terminal he.proj1 he.proj2).and
    ((hv.ratLe (hs.atValue he.proj1)).and (hv.ratLe (hs.atValue he.proj2))))

omit [(i : I) → DecidableEq (D i)] in
theorem trials (hp : Ready m x p) :
    Ready m x (fun i => (g i).menu (P i) (h i) (p i)) :=
  hh.graph.overlay.edges.keep _ fun r _ hu _ => (hh.via r).allowed (hp.via r) hu

omit [(i : I) → DecidableEq (D i)] in
theorem real (hz : Ready m x Z) :
    Ready m x (fun i => ship (P i) (Z i)) := by
  have ht : Ready m x (fun i => (Z i).toLeft) :=
    (hh.graph.edges.keep (fun i e => Sum.inl e ∈ Z i) (fun r _ he _ =>
      (he.left _).setMem (hz.via r))).change fun _ => by ext;simp
  exact ht.diff hh.prior

omit [(i : I) → DecidableEq (D i)] in
theorem deliver (hz : Ready m x Z) :
    Ready m x (fun i => (g i).delivery (h i) (P i) (Z i)) :=
  let t := hh.real hz
  (t.union (hh.replay t)).change fun i => by rw [delivery,union_comm (P i)]

end Public
end Tempo
