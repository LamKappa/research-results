import RP.SF167.TimeRange
import RP.SF167.Growth
namespace Tempo
open Finset QCode R67

variable {I : Type} {A B : I → Type}
  [∀ i,QCode (A i)] [∀ i,QCode (B i)]
  {m : Scale} {x : I → Word} {v : ∀ i, B i}
  {u : ∀ i,Option (A i)} {a : ∀ i,A i} {l : ∀ i,List (A i)}

theorem Ready.byOption (hu : Ready m x u)
    (hn : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      (∀ i, u (j i)=Option.none) → Ready m y (fun i => v (j i)))
    (hs : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ i,A (j i),Ready m y a → (∀ i,u (j i)=Option.some (a i)) →
      Ready m y (fun i => v (j i))) :
    Ready m x v := by
  apply hu.singleOpt.cases
  · let p := fun i => (u i).isSome=true
    have hr : Refines m x (fun t : Subtype p => x t.val) Subtype.val := Fast.self ..
    exact hs hr _ ((hu.via hr).unbox fun t => t.property)
      (fun t => (Option.some_get t.property).symm)
  let p := fun i => ¬(u i).isSome=true
  have hr : Refines m x (fun t : Subtype p => x t.val) Subtype.val := Fast.self ..
  apply hn hr
  intro t
  have := t.property
  cases he : u t.val with
  | none => rfl
  | some z => simp [p,he] at this

section
variable {α : Type}
def minStep (c : α → ℚ) (i : α) (o : Option α) :=
  match o with
  | none => some i
  | some j => if c i ≤ c j then some i else some j

theorem min_eq (c : α → ℚ) (l : List α) :
    l.foldr (minStep c) none=firstMin c l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih,firstMin];rfl

theorem pick_size [QCode α] (m : Scale) (c : α → ℚ) (l : List α) :
    room m (firstMin c l) ≤ m.volume 0 + room m l := by
  rcases firstMin_spec c l with h|⟨a,h,ha,_⟩
  · rw [h.1]
    exact Nat.zero_le _
  rw [h]
  change m.size (0::word a) ≤ _
  rw [Scale.more]
  exact Nat.add_le_add_left (room.member m ha) _
end

theorem Ready.least (hl : Ready m x l) {f : ∀ i,A i → ℚ} (hc : CanCall m x f) :
    Ready m x (fun i => firstMin (f i) (l i)) := by
  have hb : Tame m x (fun _ => Option.none) l (fun i => minStep (f i)) := by
    apply Tame.within ((Small.const _ (m.volume 0)).add hl.space)
    intro i t ht
    rw [min_eq]
    exact (pick_size m _ _).trans (Nat.add_le_add_left (room.part m ht) _)
  refine (hl.induct (Ready.none ..) hb ?_).change (fun _ => min_eq ..)
  intro J j y r a b ha hb _
  apply hb.byOption
  · intro U u y' t he
    exact (ha.via t).some.change fun i => by rw [he];rfl
  intro U u y' t c hv he
  have hw := hc (r.comp t) _ (ha.via t)
  have hr := hc (r.comp t) _ hv
  exact ((hw.ratLe hr).ite (ha.via t).some hv.some).change fun i => by rw [he];rfl

end Tempo
