import RP.Tempo.Sets
namespace Tempo
open QCode Finset
variable {α : Type} [QCode α]

theorem pack_append (a b : List α) : word (a++b) = word a ++ word b := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,word_cons,ih,pair,QCode.link,List.append_assoc]

theorem flatten_size (m : Scale) (l : List (List α)) :
    room m (l.foldr (· ++ ·) []) ≤ room m l := by
  induction l with
  | nil => exact le_rfl
  | cons a t ih =>
    unfold room at *
    rw [List.foldr_cons,pack_append,Scale.append,word_cons,Scale.pairing]
    omega

omit [QCode α] in
theorem flat_eq (l : List (List α)) : l.foldr (· ++ ·) [] = l.flatten := by
  induction l <;> simp_all

variable {I : Type} {A B : I → Type} {m : Scale}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)] {x : I → Word}
    {S : (i:I) → Finset (A i)}

theorem Ready.flatten {l : (i:I) → List (List (A i))} (h : Ready m x l) :
    Ready m x (fun i => (l i).flatten) := by
  have ht : Tame m x (fun i => ([] : List (A i))) l
      (fun _ a b => a++b) :=
    (h.space.pull (Tail.i (l:=l))).mono fun t =>
      (flatten_size m t.t).trans (room.part m t.sub)
  exact (h.induct (Ready.nil m x A) ht (fun _ _ _ ha hb _ => ha.append hb)).change
    fun _ => flat_eq _

theorem Ready.biUnion [∀ i,DecidableEq (B i)] (h : Ready m x S)
    (f : ∀ i,A i → Finset (B i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready m y a → (∀ i,a i ∈ S (j i)) → Ready m y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (S i).biUnion (f i)) := by
  have ht := h.serial.map (fun i a => (f i a).serial)
    (fun r b hb he => (body r b hb (fun i => mem_serial.mp (he i))).serial)
  apply ht.flatten.toSet.change
  intro i
  ext b
  simp

end Tempo
