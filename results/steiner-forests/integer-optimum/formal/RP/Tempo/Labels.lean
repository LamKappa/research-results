import RP.Tempo.Roster
namespace Tempo
open Finset QCode Tickets

section
variable {α : Type}
def takeStep (a : α) (_ : List α) := [a]
theorem take_eq (l : List α) : l.foldr takeStep []=l.take 1 := by cases l <;> rfl
end
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : Scale} {x : I → Word} {C : ∀ i, Finset (A i)}
    {Y : ∀ i,Finset (B i)} {Z : ∀ i,Selection (A i)} {f : ∀ i,B i → Finset (A i)}

theorem Ready.take_one {L : ∀ i,List (A i)} (h : Ready m x L) :
    Ready m x (fun i => (L i).take 1) := by
  have ht := Tame.sub h (fun _ => takeStep)
    (by intro i t;rw [take_eq,List.length_take];exact min_le_right ..)
    (by intro i t;rw [take_eq];exact List.take_subset ..)
  exact (h.induct (Ready.nil m x A) ht (fun _ _ _ ha _ _ =>
    ha.cons (Ready.nil ..))).change fun _ => take_eq _

variable [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]

theorem CanCall.first (hf : CanCall m x f) (hy : Ready m x Y) (hc : Ready m x C) :
    Ready m x (fun i => Tickets.first (Y i) (f i) (C i)) :=
  (hy.keep (fun i a => f i a=C i) fun r a ha _ =>
    (hf r a ha).eq (hc.via r)).serial.take_one.toSet

theorem Offers.show (hz : Offers m x Z) (hy : Ready m x Y) (hf : CanCall m x f) :
    Ready m x (fun i => showOne (Y i) (f i) (Z i)) := by
  apply hz.1.image
  intro J j y u a ha _
  exact ha.zip ((hz.2 u a ha).biUnion _ (fun v _ hc _ =>
     (hf.via (u.comp v)).first (hy.via (u.comp v)) hc))

theorem write_step (hc : Ready m x C) (hy : Ready m x Y) (hf : CanCall m x f)
    (k d : ℕ) {T : I → ℕ} {L : ∀ i,List (Page (A i) (B i))} (h : Ready m x L) :
    Ready m x (fun i => write (C i) (Y i) (f i) k d (T i) (L i)) :=
  ((choose_words hc (hy.image f (fun r a ha _ => hf r a ha)) (h.charge d) k d).show hy hf).cons h

end Tempo
