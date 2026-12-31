import RP.SF165.App.Work
import RP.SF165.App.Combine
import RP.SF165.Sale.Dispatch

namespace R65.App.Cost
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


variable (A : Rate.Atlas) (k : ℕ)

omit [∀ i,DecidableEq (D i)] in
theorem needed (hg : Given m x g) (hp : Ready m x P) :
    Judge m x (fun i => Request (g i) (P i)) :=
  hg.possible.and ((hg.free.sub hp).and (hg.serves hp).neg)

theorem recorded (test : Queries) (hg : Given m x g) (hp : Ready m x P)
    (hr : ∀ i,Request (g i) (P i)) : Ready m x (fun i => run A k (hr i)) := by
  let _ : ∀ i,Nonempty (D i) := fun i => (R65.Public.nonempty (hr i).2.2).1
  let hh := hg.ordinaryData hp
  have hd : Ready m x (fun i => index (hr i)) := Tempo.Joint.Public.namesAvailable hg
  exact issued A test hh (fun i => step (hr i)) (fun i => required (hr i))
    hd (halt_word hh k)

theorem canStop (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => (offer A k (g i) (P i)).stop) := by
  apply (needed hg hp).branch
  · intro J j y r he
    exact (halt_word ((hg.via r).ordinaryData (hp.via r)) k).change
      (fun i => (halts (he i) A k).symm)
  intro J j y r he
  exact (Ready.vac (m ∘ j) y (fun i => E (j i))).change
    fun i => by rw [offer,dite_eq_right (he i)]; rfl

theorem canBuy (test : Queries) (hg : Given m x g) (hp : Ready m x P)
    {t : I → R65.Slot Sale.M} (ht : Ready m x t) :
    Ready m x (fun i => (offer A k (g i) (P i)).take (t i)) := by
  apply (needed hg hp).branch
  · intro J j y r he
    have hh := (hg.via r).ordinaryData (hp.via r)
    have hm := recorded A k test (hg.via r) (hp.via r) he
    exact (hh.purchase65 hm (ht.via r)).change (fun i => by rw [assigned (he i) A k])
  intro J j y r he
  exact (Ready.vac (m ∘ j) y (fun i => E (j i))).change
    fun i => by rw [offer,dite_eq_right (he i)]; rfl

theorem fast (test : Queries) : FastRule (algorithm A k) := by
  intro I V E D _ _ _ _ _ _ _ _ _ m x g P hg hp
  exact ⟨canStop A k hg hp,fun ⦃_ _ _⦄ r _ ht =>
    canBuy A k test (hg.via r) (hp.via r) ht⟩

theorem apply_all (test : Queries) (hs : Stops k) (hf : Funds A) : Target :=
  reduced hs hf (fast A k test)

end
end R65.App.Cost
