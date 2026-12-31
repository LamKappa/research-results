import RP.Tempo.Access
namespace Tempo
open Finset QCode Tickets

section
variable {α : Type} [DecidableEq α]
def probe (a : α) (u : α × ℚ) (q : ℚ) := if a=u.1 then u.2 else q
theorem probe_eq (w : α → ℚ) (L : List (α × ℚ)) (a : α) :
    L.foldr (probe a) (w a) = read w L a := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    obtain ⟨b,q⟩ := u
    rw [List.foldr_cons,ih]
    rfl
theorem by_entry (w : α → ℚ) (L : List (α × ℚ)) (a : α) :
    read w L a=w a ∨ ∃ e ∈ L,read w L a=e.2 := by
  induction L with
  | nil => exact Or.inl rfl
  | cons u L ih =>
    obtain ⟨b,q⟩ := u
    rw [Tickets.read]
    split
    · exact .inr ⟨(b,q),List.mem_cons_self,rfl⟩
    rcases ih with h|⟨e,he,h⟩
    · exact .inl h
    exact .inr ⟨e,List.mem_cons_of_mem _ he,h⟩
end

variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
  {m : Scale} {x : I → Word} [∀ i,DecidableEq (A i)]
  {w : ∀ i,A i → ℚ} {L : ∀ i,List (A i × ℚ)} {a : ∀ i,A i}

theorem CanCall.read_one (h : CanCall m x w) (hl : Ready m x L) (ha : Ready m x a) :
    Ready m x (fun i => read (w i) (L i) (a i)) := by
  have hb : Tame m x (fun i => w i (a i)) L (fun i => probe (a i)) := by
    apply Small.mono (((h.atValue ha).space.add hl.space).pull (Tail.i (l:=L)))
    intro t
    dsimp only
    rw [probe_eq]
    rcases by_entry (w t.i) t.t (a t.i) with hh|⟨e,he,hh⟩
    · rw [hh];exact Nat.le_add_right _ _
    rw [hh]
    exact ((room.snd m e.1 e.2).trans (room.member m (t.sub.subset he))).trans (Nat.le_add_left ..)
  refine (hl.induct (h.atValue ha) hb ?_).change fun _ => probe_eq _ _ _
  intro J j y r v q hv hq _
  exact ((ha.via r).eq hv.proj1).ite hv.proj2 hq

theorem CanCall.lookup (h : CanCall m x w) (hl : Ready m x L) :
    CanCall m x (fun i => read (w i) (L i)) :=
  fun ⦃_ _ _⦄ r _ ha => (h.via r).read_one (hl.via r) ha
end Tempo
