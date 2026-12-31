import RP.SF167.BitsTime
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


omit [(i : I) → DecidableEq (N i)] in
theorem Ready.liftColumn (hn : Ready m x (fun i => (univ:Finset (N i))))
    (hD : Ready m x (fun i => (univ:Finset (D i)))) (hs : CanCall m x σ) (hd : Ready m x d) :
    Ready m x (fun i => Lift.col (σ i) (d i)) :=
  hn.table fun ⦃_ _ _⦄ r v hv => (hD.via r).readTable (hs r v hv) (hd.via r)

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (N i)] in
theorem Ready.liftedPrice (hg : Given m x g) (hp : Ready m x P) (ht : Ready m x t) :
    Ready m x (fun i => Lift.toll (g i) (P i) (t i)) := by
  apply ht.proj1.bySum
  · intro J j y r e he h
    exact ((he.setMem (hp.via r)).ite (Ready.fixed _ _ 0)
      (hg.cost r e he)).change fun i => by
        dsimp only
        conv_rhs => rw [←Prod.eta (t (j i)),h i]
        rfl
  intro J j y r d hd h
  exact (Ready.fixed _ _ (0:ℚ)).change fun i => by
    conv_rhs => rw [←Prod.eta (t (j i)),h i]
    rfl

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem Ready.liftedEnds (hg : Given m x g)
    (hn : Ready m x (fun i => (univ:Finset (N i))))
    (hs : CanCall m x σ) (ht : Ready m x t) :
    Ready m x (fun i => Lift.ends (g i) (σ i) (t i)) := by
  apply ht.proj1.bySum
  · intro J j y r e he h
    have hc := hg.ends r e he
    have hz := ht.proj2.via r
    exact ((hc.proj1.zip hz).zip (hc.proj2.zip hz)).change fun i => by
      dsimp only
      conv_rhs => rw [←Prod.eta (t (j i)),h i]
      rfl
  intro J j y r d hd h
  have hc := hg.ask r d hd
  have hz := ht.proj2.via r
  have hw := (hn.via r).liftColumn (hg.names.via r) (hs.via r) hd
  have hw' := (hn.via r).minusVec hz hw
  exact ((hc.proj1.zip hz).zip (hc.proj2.zip hw')).change fun i => by
    dsimp only
    conv_rhs => rw [←Prod.eta (t (j i)),h i]
    rfl

theorem Given.lifted (hg : Given m x g) (hp : Ready m x P)
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤3)
    (hs : CanCall m x σ) :
    Given m x (fun i => Lift.lift (g i) (P i) (σ i)) := by
  have ht := hn.bitsAll 3 hc
  refine ⟨hg.points.pairSpace ht,(hg.edges.universeSum hg.names).pairSpace ht,
    hg.edges.pairSpace (ht.pairSpace ht),?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro J j y r e he
    exact Ready.liftedEnds (hg.via r) (hn.via r) (hs.via r) he
  · intro J j y r d hd
    have hx := hg.ends r _ hd.proj1
    exact (hx.proj1.zip hd.proj2.proj1).zip (hx.proj2.zip hd.proj2.proj2)
  intro J j y r e he
  exact Ready.liftedPrice (hg.via r) (hp.via r) he

omit [(i : I) → DecidableEq (D i)] in
theorem Given.few (hg : Given m x g) {W : ∀ i,Finset (V i × V i)} (hw : Ready m x W) :
    Ready m x (fun i => Few.buy (g i) (W i)) :=
  hw.biUnion _ fun r _ ha _ => (hg.via r).slimPath ha.proj1 ha.proj2

omit [(i : I) → DecidableEq (D i)] in
theorem Given.doTasks (hg : Given m x g) {R : ∀ i,Finset (D i)} (hr : Ready m x R)
    (hf : Ready m x F) : Judge m x fun i => (g i).onNames (R i) (F i) :=
  hr.forAll _ fun r d hd _ => (hg.via r).walk (hf.via r) (hg.ask r d hd).proj1 (hg.ask r d hd).proj2

end
end Tempo.Joint
