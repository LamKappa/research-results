import RP.SF165.Supply.Search
import RP.SF165.Supply.RosterTime

/-! Public prices, alternative packets and their first realizable choice
in both timing models. Neither any solution nor a hidden route is used. -/
namespace R65.Supply.Cost
noncomputable section
open Tempo (Scale Word)
open Tempo.Joint
open QCode Finset
open R67 hiding Net Menu Width Pouch center packSize prec Setup
open R65.Supply.Sale
open scoped Classical

variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i,V i} {e : ∀ i,E i} {d : ∀ i,D i}
    {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Menu (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}

instance menuCode {A : Type} [QCode A] : QCode (Menu A) where
  word a := word (a.main,a.extra,a.reduction)
  sep := by
    intro a b h
    have he := QCode.sep h
    cases a;cases b;simp_all

section Choices

variable {a₀ : ∀ i,Menu (D i)} {p : ∀ i,Pouch (D i)} {w : ∀ i,Option (D i)}

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem readMenu (hs : Ready m x a₀) :
    Ready m x (fun i => ((a₀ i).main,(a₀ i).extra,(a₀ i).reduction)) := hs

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem makeMenu (hs : Ready m x (fun i => (a₀ i).main))
    (he : Ready m x (fun i => (a₀ i).extra))
    (hr : Ready m x (fun i => (a₀ i).reduction)) : Ready m x a₀ :=
  hs.zip (he.zip hr)

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem menu_choices (hs : Ready m x a₀) :
    Ready m x (fun i => (a₀ i).choices) :=
  (Ready.none m x D).cons ((readMenu hs).proj2.proj1.map _ fun _ _ hd _ => hd.some)

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem repeatName (hd : Ready m x d) :
    Ready m x (fun i => fun _ : R65.Supply.Width => d i) :=
  (rosterIndices m x).table fun ⦃_ _ _⦄ r _ _ => hd.via r

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem packet (hs : Ready m x a₀) (hw : Ready m x w) :
    Ready m x (fun i => (a₀ i).packet (w i)) := by
  apply hw.byOption
  · intro J j y r hz
    exact ((readMenu hs).proj1.via r).change fun i => by rw [hz];rfl
  intro J j y r a ha he
  exact (repeatName ha).change fun i => by rw [he];rfl

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem fee (hs : Ready m x a₀) (hw : Ready m x w) :
    Ready m x (fun i => (a₀ i).fee (w i)) := by
  apply hw.byOption
  · intro J j y r hz
    exact (Ready.fixed _ _ (0:ℚ)).change fun i => by rw [hz];rfl
  intro J j y r a ha he
  exact ((readMenu hs).proj2.proj2.via r).change fun i => by rw [he];rfl

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem pick (hs : Ready m x a₀) (test : ∀ i,Pouch (D i) → Prop)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
        ∀ p : ∀ i,Pouch (D (j i)),Ready (m ∘ j) y p →
        Judge (m ∘ j) y (fun i => test (j i) (p i))) :
    Ready m x (fun i => (a₀ i).pick (test i)) := by
  have ha := readMenu hs
  have h₁ := body (j:=id) (y:=x) (Fast.self ..) _ ha.proj1
  have h₂ := ha.proj2.proj1.filter (fun i d => test i (fun _ => d))
    (fun r _ hd _ => body r _ (repeatName hd))
  exact h₁.ite (Ready.none m x D) (h₂.headOpt.change fun _ => List.head?_filter)

omit [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (V i)] in
theorem headAt (hg : Given m x g) (hp : Ready m x p) (w : Width) :
    Ready m x (fun i => (g i).ask (p i w)) :=
  hg.ask.atValue ((rosterIndices m x).readTable hp (Ready.fixed m x w))

omit [∀ i,DecidableEq (D i)] in
theorem canReach (hg : Given m x g) (hf : Ready m x F) (hp : Ready m x p) :
    Judge m x (fun i => connects (g i) (F i) (p i)) := by
  apply Judge.allFixed
  intro w
  have hw := headAt hg hp w
  exact hg.walk hf hw.proj1 hw.proj2

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (E i)] in
theorem covers (hg : Given m x g) (hs : Ready m x S) (hp : Ready m x p) :
    Judge m x (fun i => Sale.covers (g i) (S i) (p i)) := by
  apply Judge.allFixed
  intro w
  have hw := headAt hg hp w
  exact (hw.proj1.setMem hs).and (hw.proj2.setMem hs)

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (T i)] in
theorem selected (hg : Given m x g) (hf : CanCall m x f) (hs : Ready m x S)
    (hi : Ready m x i₀) :
    Ready m x (fun i => Sale.selected (g i) (f i) (S i) (i₀ i)) :=
  pick (hf.atValue hi) _ fun r _ hp => covers (hg.via r) (hs.via r) hp

omit [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (T i)] in
theorem realized (hg : Given m x g) (hf : CanCall m x f) (hs : Ready m x F)
    (hi : Ready m x i₀) :
    Ready m x (fun i => Sale.realized (g i) (f i) (F i) (i₀ i)) :=
  pick (hf.atValue hi) _ fun r _ hp => canReach (hg.via r) (hs.via r) hp

omit [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (T i)] [∀ i,Fintype (D i)] in
theorem actualPrize (hf : CanCall m x f) (hu : CanCall m x U)
    {t : ∀ i,T i → Option (D i)} (ht : CanCall m x t) (hi : Ready m x i₀) :
    Ready m x (fun i => Sale.actual (f i) (U i) (t i) (i₀ i)) :=
  (hu.atValue hi).subRat (fee (hf.atValue hi) (ht.atValue hi))

omit [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (T i)] in
theorem earned (hg : Given m x g) (hf : CanCall m x f) (hu : CanCall m x U)
    (hs : Ready m x F) (hi : Ready m x i₀) :
    Ready m x (fun i => Sale.earned (g i) (f i) (U i) (F i) (i₀ i)) :=
  (hu.atValue hi).subRat (fee (hf.atValue hi) (realized hg hf hs hi))

end Choices
end
end R65.Supply.Cost
