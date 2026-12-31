import RP.SF167.SyncProposal
import RP.SF165.Stop.NoHit

/-! Uniform bit and record computations for the two-price leaf search.
The program is built for both scales at once. -/

namespace R65.Stop.Fast
noncomputable section
open QCode Finset R67 R67.Net Tempo.Joint
open scoped Classical
variable {I J : Type} {m : I → Tempo.Scale} {x : I → Tempo.Word} {y : J → Tempo.Word} {j : J → I}
  {V E D : I → Type}
  [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
  [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
  [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)]
  {g : ∀ i,Net (V i) (E i) (D i)} {P N F : ∀ i,Finset (E i)}
  {S U L : ∀ i,Finset (V i)} {p q : ∀ i,V i → ℚ}
  {a b c : I → ℚ} {u v : ∀ i,V i}

variable {B : ∀ i,Finset (E i ⊕ V i)}

omit [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] in
theorem combine (hp : Ready m x P) (hs : Ready m x S) :
    Ready m x (fun i => (P i).disjSum (S i)) := by
  have hi := hp.image (fun i => Sum.inl (β:=V i)) fun _ _ h _ => h.left _
  have hj := hs.image (fun i => Sum.inr (α:=E i)) fun _ _ h _ => h.right _
  exact (hi.union hj).change fun _ => by ext a;cases a <;> simp

omit [∀ i,Fintype (V i)] [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] in
theorem left_part (hu : Ready m x (fun i => (univ:Finset (E i)))) (hb : Ready m x B) :
    Ready m x (fun i => (B i).toLeft) :=
  (hu.keep (fun i e => Sum.inl e ∈ B i) (fun r _ he _ =>
    (he.left _).setMem (hb.via r))).change fun _ => by ext;simp

omit [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (V i)] in
theorem right_part (hu : Ready m x (fun i => (univ:Finset (V i)))) (hb : Ready m x B) :
    Ready m x (fun i => (B i).toRight) :=
  (hu.keep (fun i v => Sum.inr v ∈ B i) (fun r _ hv _ =>
    (hv.right _).setMem (hb.via r))).change fun _ => by ext;simp

theorem pendant (hg : Given m x g) (hp : Ready m x p) (hq : Ready m x q) :
    Given m x (fun i => Leaf.graph (g i) (p i) (q i)) := by
  have hv := hg.points
  have he := hg.edges
  refine ⟨hv.universeSum hv,he.universeSum hv,hg.names,?_,?_,?_,?_,?_⟩
  · intro J j y r u hu
    apply hu.bySum
    · intro K k z a v hv' h
      have hl := hg.ends (r.comp a) v hv'
      exact ((hl.proj1.left _).zip (hl.proj2.left _)).change fun i => by rw [h];rfl
    intro K k z a v hv' h
    exact ((hv'.left _).zip (hv'.right _)).change fun i => by rw [h];rfl
  · intro J j y r d hd
    have hs := hg.ask r d hd
    exact (hs.proj1.left _).zip (hs.proj2.left _)
  · intro J j y r u hu
    apply hu.bySum
    · exact fun a _ he' h => (hg.cost (r.comp a) _ he').change fun i => by rw [h];rfl
    intro K k z a v hv' h
    have hp' := (hv.via (r.comp a)).readTable (hp.via (r.comp a)) hv'
    have hq' := (hv.via (r.comp a)).readTable (hq.via (r.comp a)) hv'
    exact ((Ready.fixed _ _ (0:ℚ)).ratMax (hp'.subRat hq')).change fun i => by rw [h];rfl
  · intro i
    change @QCode.codeSum (V i) (V i) (g i).data.codeV (g i).data.codeV = _
    rw [hg.codeV]
  intro i
  change @QCode.codeSum (E i) (V i) (g i).data.codeE (g i).data.codeV = _
  rw [hg.codeE,hg.codeV]

theorem reward (hu : Ready m x (fun i => (univ:Finset (V i))))
    (hp : Ready m x p) (hs : Ready m x S) :
    Ready m x (fun i => Leaf.pay (p i) (S i)) := by
  apply (hu.universeSum hu).table
  intro J j y r v hv
  apply hv.bySum
  · exact fun _ _ _ h => (Ready.fixed _ _ (0:ℚ)).change fun i => by rw [h];rfl
  intro K k z a w hw h
  have he := (hu.via (r.comp a)).readTable (hp.via (r.comp a)) hw
  exact ((hw.setMem (hs.via (r.comp a))).ite he (Ready.fixed _ _ 0)).change
    fun i => by rw [h];rfl

end
end R65.Stop.Fast
