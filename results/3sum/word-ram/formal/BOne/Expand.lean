import BOne.Select

/-!
Connection between the tried populations and the number of *actual*
key matches before the final orbit test. The equality is for all input
tables, including zero weights and aliased words.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 500000
open scoped Classical
namespace BOne.Screen
open Finset BOne.Layout
variable {T I G H E U C : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [Fintype T] [Fintype E] [Fintype H]
  [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  {L : Layout T I G} {s : ℕ} (B : Block L H E U) {A : Finset (Fin s → G)}
  (D : Input H E U C s) (P : Paint H E U C s)

def viable (w : Words T I s) :=
  good B w ∧ (decode B w).1.2 = D.c P (decode B w).1.1

omit [Fintype H] [Fintype E] in
theorem chosen_iff (w : Event L E A) :
    forward L w ∈ chosen B A D P ↔ viable B D P w.2.1 := by
  simp only [chosen,mem_filter,mem_univ,true_and]
  unfold forward usable visibleRow viable
  simp only [valid,read]

omit [Fintype H] in
theorem hits_iff (w : Event L E A) :
    w ∈ hits B A D P ↔
    let v := supplier B w
    let y := (v.2,w.2.2)
    let x := v.1.1-y
    viable B D P w.2.1 ∧ v ≠ before B w ∧
      D.a P x + D.b P y = v.1.2 ∧ D.left P x + D.right P y = D.field P (before B w) := by
  simp only [hits,providers,mem_filter,mem_univ,true_and,chosen_iff]
  tauto

abbrev Slice (B : Block L H E U) (d : Fin s → G) := Windows.tensor B.windows d

def validKey (d : Fin s → G) (a : (Slice B d).Parcel) (j : Fin s → E)
    (x : SiteS H E s) :=
  viable B D P ((Slice B d).join a) ∧
    ((Slice B d).data a.1).ok D P a.2.1 a.2.2 j x

omit [Fintype H] in
theorem validKey_iff (d : ↥A) (a : (Slice B d.1).Parcel) (j : Fin s → E)
    (x : SiteS H E s) :
    let w : Event L E A := (d,(Slice B d.1).join a,j)
    let v := supplier B w
    validKey B D P d.1 a j x ↔ x = v.1.1-(v.2,j) ∧ w ∈ hits B A D P := by
  intro w v
  let L' := Slice B d.1
  let F := L'.data a.1
  have first : before B w = F.old a.2.1 a.2.2 :=
    L'.before _ _ _
  have second : supplier B w = F.new a.2.1 a.2.2 :=
    L'.after _ _ _
  unfold v
  rw [hits_iff,validKey,SplitKeys.match_iff]
  dsimp only
  rw [first,second]
  change (viable B D P w.2.1 ∧ x = (F.new a.2.1 a.2.2).1.1 - F.y a.2.2 j ∧ _) ↔
    x = (F.new a.2.1 a.2.2).1.1 - F.y a.2.2 j ∧ _
  by_cases h : x = (F.new a.2.1 a.2.2).1.1 - F.y a.2.2 j
  · rw [h]
    simp only [F,SplitKeys.y,SplitKeys.new,L',true_and]
    tauto
  · simp only [h,false_and,and_false]

def matchesFor (d : Fin s → G) : ℕ :=
  ∑ a : (Slice B d).Parcel, ∑ j : Fin s → E, ∑ x : SiteS H E s,
    if validKey B D P d a j x then 1 else 0

theorem counted (A : Finset (Fin s → G)) :
    ∑ d ∈ A, matchesFor B D P d = (hits B A D P).card := by
  have he : (hits B A D P).card = ∑ w : Event L E A,
      if w ∈ hits B A D P then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter];simp
  rw [he,← sum_attach,Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  rw [matchesFor,Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Slice B d.1).join _ _ fun a => ?_
  refine sum_congr rfl fun j _ => ?_
  simp only [validKey_iff B D P d a j,ite_and,Fintype.sum_ite_eq']
end BOne.Screen
