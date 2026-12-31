import RP.SF167.LiftedTable
namespace Tempo.Joint
open scoped Classical
noncomputable section
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a c : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Parcel
open R67.Lift
variable {N : I → Type} [∀ i,QCode (N i)] [∀ i,Fintype (N i)] [∀ i,DecidableEq (N i)]
  {σ : ∀ i,N i → Mask (D i)} {t : ∀ i,Arc (E i) (D i) (N i)} {k : ∀ i,Chord (E i) (N i)}
  {z : ∀ i,Guess (V i) (E i) (N i)}


theorem Ready.forFull {U : I → Type} [∀ i,QCode (U i)] [∀ i,Fintype (U i)]
    (h : Ready m x fun i => (univ:Finset (U i))) (p : ∀ i,U i → Prop)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → U (j i),
      Ready (m ∘ j) y a → Judge (m ∘ j) y (fun i => p (j i) (a i))) :
    Judge m x fun i => ∀ u,p i u :=
  (h.forAll p (fun r a ha _ => body r a ha)).iff (fun i => by simp)

theorem Ready.spans {L : ∀ i, Finset (Mask (N i))}
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤3)
    (hD : Ready m x (fun i => (univ:Finset (D i)))) (hs : CanCall m x σ)
    (hl : Ready m x L) :
    Judge m x (fun i => Lift.generates (σ i) (L i)) := by
  apply (hn.bitsAll 3 hc).forFull
  intro J j y r w hw
  apply Judge.imp
  · apply (hl.via r).forAll
    intro K k z t v hv _
    exact ((hn.via (r.comp t)).dual hv (hw.via t)).eq (Ready.fixed _ _ 0)
  apply (hD.via r).forFull
  intro K k z t d hd
  have hq := r.comp t
  have ht := (hn.via hq).liftColumn (hD.via hq) (hs.via hq) hd
  exact ((hn.via hq).dual ht (hw.via t)).eq (Ready.fixed _ _ 0)

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)] [∀ i,DecidableEq (N i)] in
theorem Ready.tollEdge (hp : Ready m x P) (ht : Ready m x t) :
    Ready m x fun i => Lift.raw (P i) (t i) := by
  apply ht.proj1.bySum
  · intro J j y r e he hv
    exact ((he.setMem (hp.via r)).ite (Ready.vac ..) he.singleton).change fun i => by
      conv_rhs => rw [←Prod.eta (t (j i)),hv i]
      rfl
  intro J j y r d hd hv
  exact (Ready.vac _ _ (fun i => E (j i))).change fun i => by
    conv_rhs => rw [←Prod.eta (t (j i)),hv i]
    rfl

omit [∀ i,DecidableEq (N i)] [∀ i,DecidableEq (D i)] in
theorem Given.guesses (hg : Given m x g)
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤3) :
    Ready m x (fun i => allGuesses (V i) (E i) (N i)) := by
  have ha := hn.bitsAll 3 hc
  have hi := hg.edges.pairSpace (ha.pairSpace ha)
  have hv := hg.points.pairSpace ha
  have ht := hn.totalCount.ready
  have hs := hi.variablePicks 3 ht hc
  have h₀ : Ready m x (fun i => 4*Fintype.card (N i)) :=
    (Ready.fixed m x (4:ℕ)).mulNat ht
  have hw := (hv.pairSpace hv).variablePicks (4*3) h₀ (fun i => Nat.mul_le_mul_left 4 (hc i))
  exact hs.productSet hw


end
end Tempo.Joint
