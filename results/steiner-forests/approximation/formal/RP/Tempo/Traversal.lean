import RP.Tempo.Frames

namespace Tempo
open QCode
variable {α β : Type} [QCode α] [QCode β]
variable {m : Scale}

@[simp] theorem word_nil : word ([] : List α) = [] := rfl
@[simp] theorem word_cons (a : α) (l : List α) : word (a::l) = pair (word a) (word l) := rfl
@[simp] theorem word_pair (a : α) (b : β) : word (a,b) = pair (word a) (word b) := rfl

theorem room.ask_le (m : Scale) (x a b : Word) :
    m.size (ask x a b) ≤ 8 + 2*m.size x + 2*m.size a + m.size b := by
  have ha := m.upper x (pair a b)
  have hb := m.upper a b
  unfold ask
  omega

theorem scale_walk {q : Program} {f : α → β → β}
    {x : Word} {init : β} {l : List α} {N T : ℕ}
    (hex : m.size x ≤ N) (hinit : room m init ≤ N)
    (hl : room m l ≤ N) (hn : ∀ o, o <:+ l → room m (o.foldr f init) ≤ N)
    (hs : ∀ a t, a::t <:+ l →
      let w := q.run m (ask x (word a) (word (t.foldr f init)))
      w.1 = word (f a (t.foldr f init)) ∧ w.2 ≤ T) :
    ∀ (t : List α) (j : ℕ), t <:+ l → (word t).length ≤ j →
      let r := walkAux m (q.run m) x (word init) j (word t)
      r.1 = word (t.foldr f init) ∧
      r.2 ≤ (t.length+1) * (T+(10+6*N)^8) := by
  have hcharge (t : List α) (ht : t <:+ l) :
      m.fee (ask x (word init) (word t)) (word (t.foldr f init)) ≤ (10+6*N)^8 := by
    have hw := room.ask_le m x (word init) (word t)
    have := (room.part m ht).trans hl
    have := hn t ht
    unfold room at *
    exact Nat.pow_le_pow_left (by omega) _
  intro t
  induction t with
  | nil =>
    intro j hh _
    have hv := hcharge [] hh
    simp only [word_nil,List.foldr_nil] at hv
    cases j <;> simp only [word_nil,walkAux,pay,ite_true, List.foldr_nil,
      List.length_nil,Nat.zero_add,Nat.one_mul, true_and]
    all_goals omega
  | cons a t ih =>
    intro j ht hlen
    rw [word_cons] at hlen
    have ep : (pair (word a) (word t)).length=1+(word a).length+(word t).length := by
      simp [pair,QCode.link];omega
    cases j with
    | zero => omega
    | succ j =>
      have hr := ih j ((List.suffix_cons a t).trans ht) (by omega)
      have ha := hs a t ht
      have hb := hcharge _ ht
      simp only [List.foldr_cons,word_cons] at hb
      have ne : pair (word a) (word t) ≠ [] := by simp [pair,QCode.link] 
      simp only [word_cons,walkAux,ite_eq_right ne,rest_pair,first_pair,hr.1,pay,
        List.foldr_cons,ha.1,true_and,List.length_cons]
      rw [Nat.succ_mul]
      exact (by have := hr.2; have := ha.2;omega)

end Tempo
