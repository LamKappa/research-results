import Word3.OrbitAverage
import Mathlib.Data.Finset.Max

/-! Greedy covering by translations. A constant number of steps halves
any residual set. Indexing all selected translates also specifies a unique
first receiver, without filtering providers by receiver status. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit.Cover
open Finset
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

def hits (X T : Finset V) (a : V) := T.filter fun x => x-a ∈ X

omit [Fintype V] in
theorem hits_sub (X T : Finset V) (a : V) : hits X T a ⊆ T := filter_subset _ _

theorem hits_total (X T : Finset V) : (∑ a : V, (hits X T a).card) = T.card * X.card := by
  unfold hits
  simp only [card_filter]
  rw [sum_comm,←smul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro x _
  let e : V ≃ V := ⟨fun y => x-y,fun y => x-y,fun y => sub_sub_cancel x y, fun y => sub_sub_cancel x y⟩
  have he := Fintype.sum_equiv e (fun a => if x-a ∈ X then 1 else 0)
    (fun a => if a ∈ X then 1 else 0) (fun _ => rfl)
  rw [he,←card_filter]
  simp

theorem hits_large (X T : Finset V) (d : ℕ) (hd : Fintype.card V ≤ d * X.card) :
    ∃ a, T.card ≤ d * (hits X T a).card := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => (hits X T a).card) univ_nonempty
  have hsum := sum_le_sum (s:=univ) ha
  rw [hits_total,sum_const,card_univ,smul_eq_mul] at hsum
  have hpos : 0 < X.card := Nat.pos_of_ne_zero (by
    intro he
    rw [he,mul_zero] at hd
    exact (Fintype.card_pos (α:=V)).not_ge hd)
  refine ⟨a,Nat.le_of_mul_le_mul_right ?_ hpos⟩
  exact hsum.trans ((Nat.mul_le_mul_right _ hd).trans_eq (by ring))

def rest (X T U : Finset V) : Finset V :=
  T.filter (fun x => ∀ a ∈ U, x-a ∉ X)

theorem rest_insert (X T U : Finset V) (a : V) :
    rest X T (insert a U) = rest X T U \ hits X (rest X T U) a := by
  ext x
  simp only [rest,hits,mem_filter,mem_sdiff,forall_mem_insert]
  tauto

theorem rest_union (X T U W : Finset V) :
    rest X T (U ∪ W) = rest X (rest X T U) W := by
  ext x
  simp only [rest,mem_filter,mem_union]
  grind

private theorem greedy_aux (X T : Finset V) (d : ℕ) (hd : Fintype.card V ≤ d * X.card)
    (n : ℕ) : ∃ U : Finset V, U.card ≤ n ∧ (d+n) * (rest X T U).card ≤ d*T.card := by
  induction n with
  | zero => exact ⟨∅,le_rfl,by simp [rest]⟩
  | succ n ih =>
    obtain ⟨U,hu,hr⟩ := ih
    let R := rest X T U
    obtain ⟨a,ha⟩ := hits_large X R d hd
    let H := hits X R a
    have hsum : (R \ H).card + H.card = R.card :=
      card_sdiff_add_card_eq_card (hits_sub _ _ _)
    have ht : (R \ H).card ≤ d*H.card :=
      (card_le_card sdiff_subset).trans ha
    refine ⟨insert a U,(card_insert_le _ _).trans (Nat.succ_le_succ hu),?_⟩
    rw [rest_insert]
    calc
      _ = (d+n)*(R \ H).card + (R \ H).card := by
        change (d+n.succ)*(R \ H).card = _
        rw [Nat.succ_eq_add_one]
        ring
      _ ≤ (d+n)*(R \ H).card + (d+n)*H.card := Nat.add_le_add_left
        (ht.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) _
      _ = (d+n)*R.card := by rw [←mul_add,hsum]
      _ ≤ _ := hr

theorem halve (X T : Finset V) (d : ℕ) (hd : Fintype.card V ≤ d * X.card) :
    ∃ U : Finset V, U.card ≤ d ∧ 2 * (rest X T U).card ≤ T.card := by
  obtain ⟨U,hu,hr⟩ := greedy_aux X T d hd d
  have hpos : 0 < d := Nat.pos_of_ne_zero (by
    intro he
    rw [he,zero_mul] at hd
    exact (Fintype.card_pos (α:=V)).not_ge hd)
  rw [←mul_two,mul_assoc] at hr
  exact ⟨U,hu,Nat.le_of_mul_le_mul_left hr hpos⟩

theorem shrink (X T : Finset V) (d : ℕ) (hd : Fintype.card V ≤ d * X.card)
    (m : ℕ) : ∃ U : Finset V, U.card ≤ d*m ∧ 2^m * (rest X T U).card ≤ T.card := by
  induction m with
  | zero => exact ⟨∅,by simp,by simp [rest]⟩
  | succ m ih =>
    obtain ⟨U,hu,hr⟩ := ih
    obtain ⟨W,hw,ht⟩ := halve X (rest X T U) d hd
    refine ⟨U ∪ W, (card_union_le _ _).trans ?_,?_⟩
    · rw [Nat.mul_succ]
      exact Nat.add_le_add hu hw
    · rw [rest_union,pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ ht).trans hr

def First {n : ℕ} (X : Finset V) (u : Fin n → V) (x : V) (i : Fin n) : Prop :=
  x-u i ∈ X ∧ ∀ j < i, x-u j ∉ X

theorem cover (X : Finset V) (d m : ℕ) (hd : Fintype.card V ≤ d * X.card)
    (hm : Fintype.card V < 2^m) :
    ∃ n ≤ d*m, ∃ u : Fin n → V, ∀ x, ∃! i, First X u x i := by
  obtain ⟨U,hu,hr⟩ := shrink X univ d hd m
  rw [card_univ] at hr
  have hcover (x : V) : ∃ a ∈ U, x-a ∈ X := by
    by_contra! he
    have hx : x ∈ rest X univ U := mem_filter.mpr ⟨mem_univ _,he⟩
    exact hm.not_ge ((Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨_,hx⟩)).trans hr)
  let e : Fin U.card ≃ ↥U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let u := fun i => (e i).val
  refine ⟨U.card,hu,u,?_⟩
  intro x
  let S := univ.filter (fun i => x-u i ∈ X)
  obtain ⟨a,ha,hx⟩ := hcover x
  have hn : S.Nonempty :=
    ⟨e.symm ⟨a,ha⟩,mem_filter.mpr ⟨mem_univ _,by simpa [u] using hx⟩⟩
  have hfirst : First X u x (S.min' hn) := by
    refine ⟨(mem_filter.mp (min'_mem S hn)).2,?_⟩
    intro j hj hc
    exact hj.not_ge (min'_le S _ (mem_filter.mpr ⟨mem_univ _,hc⟩))
  refine ⟨_,hfirst,?_⟩
  intro j hj
  exact le_antisymm (le_of_not_gt fun h => hj.2 _ h hfirst.1)
    (min'_le S _ (mem_filter.mpr ⟨mem_univ _,hj.1⟩))

end Word3.Orbit.Cover
