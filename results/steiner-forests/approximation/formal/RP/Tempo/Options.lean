import RP.Tempo.Aggregate
namespace Tempo
open QCode Finset
variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : Scale} {x y z : I → Word}
    {a : ∀ i,A i} {b : ∀ i,B i} {l : ∀ i,List (A i)}

theorem Fast.cat (h : Fast m x y) (g : Fast m x z) :
    Fast m x (fun i => y i++z i) := by
  apply (h.both g).thenDo
  apply Fast.atom .cat
  · intro i;simp only [Op.effect,first_pair,rest_pair]
  apply Small.mono (Small.refl _)
  intro i
  simp only [Scale.append,Scale.pairing]
  omega

theorem Fast.trim (h : Fast m x y) : Fast m x (fun i => (y i).tail) := by
  apply h.thenDo
  apply Fast.atom .tail (fun _ => rfl)
  apply Small.mono (Small.refl _)
  intro i
  dsimp
  cases y i <;> simp [Op.effect]

theorem Fast.dropTag (h : Fast m x y) : Fast m x (fun i => rest (y i)) := by
  apply h.thenDo
  apply Fast.atom .nextField (fun _ => rfl)
  apply Small.mono (Small.refl _)
  intro i
  have hl := congrArg m.size (List.take_append_drop ((y i).headD 0).num.natAbs (y i).tail)
  rw [Scale.append] at hl
  have hw : m.size (y i).tail ≤ m.size (y i) := by cases y i <;> simp
  change m.size (rest (y i)) ≤ _
  unfold rest
  omega

namespace Ready
theorem convert (h : Ready m x a) (he : ∀ i,word (a i)=word (b i)) :
    Ready m x b := h.use.change he

theorem restrict (h : Ready m x a) (p : I → Prop) :
    Ready m (fun i : Subtype p => x i) (fun i => a i) := h.pull _

theorem some (h : Ready m x a) : Ready m x (fun i => Option.some (a i)) :=
  (Fast.fixed m x [0]).cat h.use

theorem none (m : Scale) (x : I → Word) (A : I → Type) [∀ i,QCode (A i)] :
    Ready m x (fun i => (Option.none : Option (A i))) := Fast.fixed _ _ []

theorem tail (h : Ready m x l) : Ready m x (fun i => (l i).tail) := by
  apply h.use.dropTag.change
  intro i
  dsimp only
  cases l i with
  | nil => rfl
  | cons a t => exact rest_pair .. 

theorem singleOpt {q : ∀ i,Option (A i)} (h : Ready m x q) :
    Judge m x (fun i => (q i).isSome=true) := by
  have ht := (h.eq (Ready.none m x A)).neg
  exact ht.iff fun i => by cases q i <;> simp

theorem unbox {q : ∀ i,Option (A i)} (h : Ready m x q) (ht : ∀ i,(q i).isSome=true) :
    Ready m x (fun i => (q i).get (ht i)) := by
  apply h.use.trim.change
  intro i
  have aux {α : Type} [QCode α] (v : Option α) (h : v.isSome=true) :
      (word v).tail=word (v.get h) := by
    cases v with
    | none => simp at h
    | some _ => rfl
  exact aux (q i) (ht i)

theorem fromOption {q : ∀ i,Option (A i)} (h : Ready m x q) (g : Ready m x a) :
    Ready m x (fun i => (q i).getD (a i)) := by
  apply h.singleOpt.cases
  · apply ((h.restrict _).unbox (fun i => i.property)).change
    intro i
    have aux {α : Type} (v : Option α) (h : v.isSome=true) (w : α) :
        v.get h=v.getD w := by cases v <;> simp_all
    exact aux (q i.val) i.property _
  apply (g.restrict _).change
  intro i
  have he := i.property
  cases hq : q i.val with
  | none => rfl
  | some b => simp [hq] at he

theorem headOpt (h : Ready m x l) : Ready m x (fun i => (l i).head?) := by
  apply h.isEmpty.cases
  · exact (Ready.none m _ _).change fun i => by simp [i.property]
  let p := fun i => l i≠[]
  let v := fun i : Subtype p => (l i.val).head i.property
  have hd : Ready m (fun i : Subtype p => x i) v := by
    apply (h.restrict p).use.thenDo
    apply Fast.atom .firstField
    · intro i
      have he := List.cons_head_tail i.property
      change first (word (l i.val))=_
      rw [← he]
      exact first_pair ..
    apply Small.mono (Small.refl _)
    intro i
    exact room.member m (List.head_mem i.property)
  exact hd.some.change fun i => (List.head?_eq_some_head i.property).symm
end Ready
end Tempo
