import RP.SF165.Stop.FastUpdate
import RP.SF165.Stop.FastBatch
import RP.SF165.Stop.Driver

/-! Any fixed length of the actual exhaustive clock is computable on
the same two scales. Each recursive call starts from a newly computed
state, not a nominal independently generated list. -/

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

namespace InHand
variable {d : ∀ i,Domain (V i) (E i) (D i)} (h : InHand m x d)
    {s : ∀ i,State (V i) (E i)}
include h

open R65.Stop.Units

theorem step (hs : Ready m x s) (k t : ℕ) {z : I → Draw} (hz : Ready m x z) :
    Ready m x (fun i => (d i).next k t (s i) (z i)) :=
  h.action hs ((h.shop hs t).batch h.net (h.menu hs) k hz)

theorem best (hs : Ready m x s) (k t n : ℕ) {cost : ∀ i, Finset (E i) → ℚ}
    (hc : CanCall m x cost) :
    Ready m x (fun i => (d i).best k (cost i) t n (s i)) := by
  induction n generalizing I t with
  | zero => exact hs.proj1.proj1
  | succ n ih =>
    have hu := Ready.fixed m x (univ:Finset Draw).serial
    have hl := hu.map (fun i z => (d i).best k (cost i) (t+1) n ((d i).next k t (s i) z))
      (fun r _ hz _ => by
        have h' := h.via r
        have hs' := h'.step (hs.via r) k t hz
        exact ih h' hs' (t+1) (hc.via r))
    exact (hl.cheapest hc hs.proj1.proj1).change fun i => by rw [Domain.best]

end InHand

end
end R65.Stop.Fast
