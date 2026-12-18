import RP.Tempo.Branch
import RP.Tempo.ListMap
namespace Tempo
open QCode

variable {I : Type} {A : I → Type} {m : Scale}
    [∀ i,QCode (A i)] {l : (i:I) → List (A i)} {x : I → Word}

theorem Tame.sub (h : Ready m x l) (f : (i : I) → A i → List (A i) → List (A i))
    (hc : ∀ i t,(List.foldr (f i) [] t).length ≤ t.length)
    (hs : ∀ i t, List.foldr (f i) [] t ⊆ t) :
    Tame m x (fun _ => []) l f := by
  have ht := h.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul h.space))
  apply Small.mono (ht.pull (Tail.i (l:=l)))
  intro t
  exact (room.total m (x:=room m (l t.i)) fun _ ha =>
    room.member m (t.sub.subset (hs _ t.t ha))).trans
      (Nat.mul_le_mul_right _ ((hc t.i t.t).trans (t.sub.length_le)))

section
variable {α : Type} (p : α → Prop) [DecidablePred p]
def retain (a : α) (r : List α) := if p a then a::r else r

theorem retained (t : List α) :
    t.foldr (retain p) [] = t.filter (fun a => decide (p a)) := by
  induction t with
  | nil => rfl
  | cons a b ih => by_cases he : p a <;> simp [ih,retain,he]
end

theorem Ready.filter (h : Ready m x l) (p : ∀ i,A i → Prop) [∀ i,DecidablePred (p i)]
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
       Refines m x y j → ∀ a : (i:J) → A (j i),
       Ready m y a → (∀ i,a i ∈ l (j i)) → Judge m y (fun i => p (j i) (a i))) :
    Ready m x (fun i => (l i).filter (fun a => decide (p i a))) := by
  have hb := Tame.sub h (fun i => retain (p i))
    (by intro i t;rw [retained];exact List.filter_sublist.length_le)
    (by intro i t;rw [retained];exact List.filter_sublist.subset)
  apply Ready.change (h.induct (Ready.nil m x A) hb ?_)
  · exact fun _ => retained .. 
  intro J j y r a b ha hb hm
  exact (body r a ha hm).ite (ha.cons hb) hb

theorem Ready.isEmpty (h : Ready m x l) : Judge m x (fun i => l i = []) :=
  h.eq (Ready.nil m x A)

theorem Ready.mem {v : ∀ i,A i} (h : Ready m x v) (hl : Ready m x l) :
    Judge m x (fun i => v i ∈ l i) := by
  classical
  have hs := hl.filter (fun i a => a=v i) fun r _ ha _ => ha.eq (h.via r)
  apply hs.isEmpty.neg.iff
  intro i
  constructor
  · intro hne
    by_contra hn
    apply hne
    rw [List.eq_nil_iff_forall_not_mem]
    intro a ha
    have := (List.mem_filter.mp ha).2
    exact hn ((of_decide_eq_true this) ▸ (List.mem_filter.mp ha).1)
  intro hm he
  have hmem : v i ∈ (l i).filter (fun a => decide (a=v i)) :=
    List.mem_filter.mpr ⟨hm,decide_eq_true rfl⟩
  simp [he] at hmem

theorem Ready.headD {v : ∀ i,A i} (hl : Ready m x l) (h : Ready m x v) :
    Ready m x (fun i => (l i).headD (v i)) := by
  apply hl.isEmpty.cases
  · exact (h.pull _).change (fun i => by simp [i.property])
  · let p := fun i => l i ≠ []
    have h' := hl.pull (Subtype.val (p:=p))
    apply h'.use.thenDo
    apply Fast.atom .firstField
    · intro i
      have he : l i.val ≠ [] := i.property
      cases heq : l i.val with
      | nil => exact (he heq).elim
      | cons a t => simp [Op.effect,heq]
    apply Small.mono (Small.refl _)
    intro i
    have he : l i.val ≠ [] := i.property
    dsimp only
    cases heq : l i.val with
    | nil => exact (he heq).elim
    | cons a t => exact room.letter m a t

end Tempo
