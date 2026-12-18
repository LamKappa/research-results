import RP.Tempo.Options
namespace Tempo
open QCode
section
variable {α : Type}
def retainTail (d n : ℕ) (a : α) (l : List α) :=
  if n+l.length < d then a::l else l

theorem tail_eq (d n : ℕ) (t : List α) :
    t.foldr (retainTail d n) []=t.drop (t.length-(d-n)) := by
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [List.foldr_cons,ih,retainTail,List.length_drop,List.length_cons]
    split
    · rw [show t.length-(d-n)=0 by omega,show t.length+1-(d-n)=0 by omega]
      rfl
    rw [show t.length+1-(d-n)=t.length-(d-n)+1 by omega]
    rfl

variable [DecidableEq α]
def counting (a v : α) (b : ℕ) := if v=a then 0 else b+1
theorem idx_eq (a : α) (l : List α) : l.foldr (counting a) 0=l.idxOf a := by
  induction l <;> simp [counting,List.idxOf_cons, *]
end

variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : Scale} {x : I → Word} {l : ∀ i,List (A i)} {n : I → ℕ} {a : ∀ i,A i}

theorem natural_header (m : Scale) (n : ℕ) : room m n ≤ n+4 := by
  change m.size [(n:ℚ)] ≤ _
  rw [Scale.more,Scale.empty,Nat.add_zero]
  exact m.header n

namespace Ready

theorem drop (h : Ready m x l) (hn : Ready m x n) :
    Ready m x (fun i => (l i).drop (n i)) := by
  have hb := Tame.sub h (fun i => retainTail (l i).length (n i))
    (by intro i t;rw [tail_eq,List.length_drop];omega)
    (by intro i t;rw [tail_eq];exact (List.drop_suffix _ _).subset)
  refine (h.induct (nil _ _ _) hb ?_).change ?_
  · intro J j y r p t hp ht _
    have he := ((h.length.via r).natLe ((hn.via r).addNat ht.length)).neg.iff
      (fun _ => not_le)
    exact he.ite (hp.cons ht) ht
  intro i
  rw [tail_eq]
  by_cases ht : n i ≤ (l i).length
  · rw [Nat.sub_sub_self ht]
  rw [List.drop_eq_nil_of_le (le_of_not_ge ht),List.drop_eq_nil_of_le (by omega)]

theorem getOpt (h : Ready m x l) (hn : Ready m x n) :
    Ready m x (fun i => (l i)[n i]?) :=
  (h.drop hn).headOpt.change fun _ => List.head?_drop

theorem unwrap {w : ∀ i,Option (A i)} (h : Ready m x w)
    (hv : ∀ i,w i=Option.some (a i)) :
    Ready m x a := by
  apply h.use.trim.change
  intro i
  rw [hv]
  rfl

theorem value {q : ∀ i,Fin (n i)} (h : Ready m x q) : Ready m x (fun i => (q i).val) := h
theorem fin {q : ∀ i,Fin (n i)} (h : Ready m x (fun i => (q i).val)) : Ready m x q := h

theorem get (h : Ready m x l) {u : ∀ i,Fin (l i).length} (hu : Ready m x u) :
    Ready m x (fun i => (l i).get (u i)) :=
  (h.getOpt hu.value).unwrap fun i => List.getElem?_eq_getElem (u i).isLt

theorem index [∀ i, DecidableEq (A i)] (h : Ready m x l) (ha : Ready m x a) :
    Ready m x (fun i => (l i).idxOf (a i)) := by
  have hb : Tame m x (fun _ => 0) l (fun i => counting (a i)) := by
    apply Small.mono ((h.lengthBound.add (Small.const _ 4)).pull (Tail.i (l:=l)))
    intro t
    dsimp only
    rw [idx_eq]
    exact (natural_header m _).trans (Nat.add_le_add_right
      (List.idxOf_le_length.trans t.sub.length_le) 4)
  exact (h.induct (fixed m x 0) hb (fun r _ _ hp ht _ =>
    (hp.eq (ha.via r)).ite (fixed _ _ 0) (ht.addNat (fixed _ _ 1)))).change
      fun _ => idx_eq ..

end Ready
end Tempo
