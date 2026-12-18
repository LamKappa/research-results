import RP.Tempo.Compose
namespace Tempo
open QCode
def room (m : Scale) {α : Type} [QCode α] (a : α) := m.size (word a)
namespace room
variable {α β : Type} [QCode α] [QCode β] (m : Scale)
theorem fst (a : α) (b : β) : room m a ≤ room m (a,b) := m.left .. 
theorem snd (a : α) (b : β) : room m b ≤ room m (a,b) := m.right ..
theorem pair_le (a : α) (b : β) : room m (a,b) ≤ 4+2*room m a + room m b :=
  m.upper ..
theorem letter (a : α) (l : List α) : room m a ≤ room m (a::l) := m.left ..
theorem longer (a : α) (l : List α) : room m l ≤ room m (a::l) := m.right ..
theorem plus_head (a : α) (l : List α) : room m l+1 ≤ room m (a::l) := by
  change m.size (word l)+1 ≤ m.size (pair (word a) (word l))
  rw [Scale.pairing]
  have := m.at_least ((word a).length:ℚ)
  omega
theorem member {l : List α} {a : α} (h : a ∈ l) : room m a ≤ room m l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rcases List.mem_cons.mp h with e|h
    · subst a;apply letter
    exact (ih h).trans (longer ..)
theorem part {l w : List α} (h : l <:+ w) : room m l ≤ room m w := by
  obtain ⟨t,rfl⟩ := h
  induction t with
  | nil => exact le_rfl
  | cons a t ih => exact ih.trans (longer ..)
theorem count (l : List α) : l.length ≤ room m l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => exact (Nat.succ_le_succ ih).trans (plus_head ..)
theorem total {l : List α} {x : ℕ} (h : ∀ a ∈ l,room m a ≤ x) :
    room m l ≤ l.length*(4+2*x) := by
  induction l with
  | nil => simp [room,show word ([] : List α)=[] from rfl]
  | cons a l ih =>
    have e : room m (a::l) ≤ 4+2*room m a +room m l := m.upper ..
    rw [List.length_cons,Nat.succ_mul]
    have := h a List.mem_cons_self
    have := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    omega
end room

variable {I J : Type} {A B : I → Type}
  [∀ i, QCode (A i)] [∀ i, QCode (B i)]
  {m : Scale} {x y : I → Word} {v : (i : I) → A i} {w : (i : I) → B i}

def Ready (m : Scale) (x : I → Word) {A : I → Type} [∀ i, QCode (A i)]
    (v : ∀ i, A i) := Fast m x (fun i => word (v i))

namespace Ready

theorem start (m : Scale) (v : ∀ i,A i) :
    Ready m (fun i => word (v i)) v := Fast.self .. 

theorem use (h : Ready m x v) : Fast m x (fun i => word (v i)) := h

theorem space (h : Ready m x v) :
    Small (fun i => m.size (x i)) (fun i => room m (v i)) :=
  h.use.space

theorem pull (h : Ready m x v) (j : J → I) :
    Ready m (fun i => x (j i)) (fun i => v (j i)) := h.use.pull _

theorem change (h : Ready m x v) {v' : (i : I) → A i} (e : ∀ i,v i=v' i) :
    Ready m x v' := by rw [← funext e]; exact h

theorem after (h : Fast m x y) (g : Ready m y v) : Ready m x v :=
  h.thenDo g

theorem zip (h : Ready m x v) (g : Ready m x w) :
    Ready m x (fun i => (v i,w i)) := h.use.both g

theorem cons {l : (i:I) → List (A i)} (h : Ready m x v) (g : Ready m x l) :
    Ready m x (fun i => v i :: l i) := h.use.both g

theorem nil (m : Scale) (x : I → Word) (A : I → Type) [∀ i,QCode (A i)] :
    Ready m x (fun i => ([] : List (A i))) := Fast.fixed _ _ []

theorem proj1 {z : ∀ i,A i × B i} (h : Ready m x z) :
    Ready m x (fun i => (z i).1) :=
  Fast.left (z:=fun i => word (z i).2) h

theorem proj2 {z : ∀ i,A i × B i} (h : Ready m x z) :
    Ready m x (fun i => (z i).2) :=
  Fast.right (y:=fun i => word (z i).1) h

end Ready
end Tempo
