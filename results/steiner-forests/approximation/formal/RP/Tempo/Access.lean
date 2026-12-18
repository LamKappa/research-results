import RP.Tempo.Catalogue

namespace Tempo
open Finset QCode Tickets

/-- A family of functions, uniformly evaluated when given an actual
argument. This alone does not enumerate any underlying function space. -/
def CanCall {I : Type} (m : Scale) (x : I → Word) {A B : I → Type}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)] (f : ∀ i,A i → B i) :=
  ∀ ⦃J : Type⦄ ⦃j : J → I⦄ ⦃y : J → Word⦄, Refines m x y j →
    ∀ a : (t : J) → A (j t), Ready m y a →
    Ready m y (fun t => f (j t) (a t))

variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
  {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
  {f : ∀ i,A i → B i}

theorem CanCall.via (h : CanCall m x f) (r : Refines m x y j) :
    CanCall m y (fun t => f (j t)) :=
  fun ⦃_ _ _⦄ t => h (r.comp t)

theorem CanCall.atValue (h : CanCall m x f) {a : ∀ i,A i} (ha : Ready m x a) :
    Ready m x (fun i => f i (a i)) :=
  h (j:=id) (Fast.self m x) _ ha

theorem CanCall.fixed (m : Scale) (x : I → Word) (A : I → Type) [∀ i,QCode (A i)]
    {β : Type} [QCode β] (b : β) :
    CanCall m x (fun i (_ : A i) => b) :=
  fun ⦃_ _ _⦄ _ _ _ => Ready.fixed .. 

namespace Ready
theorem anyOf {S : (i:I) → Finset (A i)}
    (h : Ready m x S) (p : ∀ i,A i → Prop)
    (body : ∀ ⦃J : Type⦄ ⦃j : J → I⦄ ⦃y : J → Word⦄,
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready m y a → (∀ i,a i ∈ S (j i)) → Judge m y (fun i => p (j i) (a i))) :
    Judge m x (fun i => ∃ a ∈ S i,p i a) :=
  (h.forAll (fun i b => ¬p i b) fun r b hb he => (body r b hb he).neg).neg.iff
    (fun _ => by simp)
end Ready

section
variable {S : ∀ i,Finset (A i)}
    {w : ∀ i,A i → ℚ} {F : ∀ i,Fam (A i)} {C : ∀ i,Book (A i)}
    {b : ∀ i,A i → Book (A i)}

theorem CanCall.book [∀ i,DecidableEq (A i)] (h : Ready m x F) (k d : ℕ) :
    CanCall m x (fun i => books (F i) k d) :=
  fun ⦃_ _ _⦄ r _ ha => (h.via r).book k d (k+1) d ha.singleton

theorem CanCall.cleared (h : CanCall m x w) (hs : Ready m x S) :
    Ready m x (fun i => Tickets.cleared (w i) (S i)) :=
  hs.setProd w fun r a ha _ => h r a ha

theorem CanCall.miss (h : CanCall m x w) (hf : Ready m x F) :
    Ready m x (fun i => Tickets.miss (w i) (F i)) :=
  hf.setProd (fun i => skip (w i)) (fun r _ ha _ =>
    (Ready.fixed _ _ (1:ℚ)).subRat ((h.via r).cleared ha))

theorem CanCall.safe (h : CanCall m x w) (hc : Ready m x C) :
    Judge m x (fun i => Tickets.safe (C i) (w i)) := by
  apply hc.forAll (fun i z => ∃ X ∈ z.2,∀ a ∈ X,w i a ≠ 0)
  intro J j y r z hz _
  apply hz.proj2.anyOf (fun i X => ∀ a ∈ X,w (j i) a ≠ 0)
  intro K k y' r' a ha _
  exact ha.forAll _ (fun r'' b hb _ =>
    ((h.via (r.comp r')) r'' b hb).ne (Ready.fixed _ _ (0:ℚ)))

theorem CanCall.evaluate (h : CanCall m x w) (hc : Ready m x C) :
    Ready m x (fun i => potential (C i) (w i)) :=
  hc.setSum (fun i z => Tickets.miss (w i) z.2)
    fun r _ hz _ => (h.via r).miss hz.proj2

theorem CanCall.live (h : CanCall m x w) (hs : Ready m x S) (hb : CanCall m x b) :
    Ready m x (fun i => Tickets.live (S i) (b i) (w i)) :=
  hs.keep (fun i a => w i a=0 ∧ Tickets.safe (b i a) (w i)) (fun r a ha _ =>
    ((h r a ha).eq (Ready.fixed _ _ (0:ℚ))).and ((h.via r).safe (hb r a ha)))

theorem CanCall.total {v : ∀ i,A i → ℚ} (h : CanCall m x w)
    (hs : Ready m x S) (hv : CanCall m x v) (hb : CanCall m x b) :
    Ready m x (fun i => Tickets.total (S i) (v i) (b i) (w i)) :=
  hs.setSum (fun i a => v i a*(w i a + potential (b i a) (w i))) (fun r a ha _ =>
    (hv r a ha).mul ((h r a ha).add ((h.via r).evaluate (hb r a ha))))

theorem CanCall.toggle [∀ i,DecidableEq (A i)] (h : CanCall m x w) {a : ∀ i,A i} (ha : Ready m x a) (q : ℚ) :
    CanCall m x (fun i => Tickets.toggle (w i) (a i) q) :=
  fun ⦃_ _ _⦄ r t ht => (ht.eq (ha.via r)).ite (Ready.fixed _ _ q) (h r t ht)

end
end Tempo
