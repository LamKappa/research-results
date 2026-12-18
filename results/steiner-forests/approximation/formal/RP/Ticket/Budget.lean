import RP.Ticket.Catalogue
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I] {k m d : ℕ} {F : Fam I}
    {A C X : Finset I} {w : I → ℚ} {B : Book I} {i : I}

theorem pricing_union {L J : Type} [DecidableEq J] (s : Finset L) (b : L → Finset J)
    (p : J → ℚ) (hp : ∀ j,0 ≤ p j) :
    ∑ j ∈ s.biUnion b,p j ≤ ∑ l ∈ s, ∑ j ∈ b l,p j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have eq : (insert a s).biUnion b = b a ∪ s.biUnion b := by
      ext j
      rw [mem_biUnion,mem_union,mem_biUnion]
      simp only [mem_insert]
      constructor
      · rintro ⟨i,rfl|hi,hj⟩
        · exact .inl hj
        exact .inr ⟨_,hi,hj⟩
      rintro (hj|⟨i,hi,hj⟩)
      · exact ⟨a,.inl rfl,hj⟩
      exact ⟨i,.inr hi,hj⟩
    rw [eq,sum_insert ha]
    have hu : (∑ j ∈ b a ∪ s.biUnion b,p j)+(∑ j ∈ b a ∩ s.biUnion b,p j)
        = (∑ j ∈ b a,p j)+(∑ j ∈ s.biUnion b,p j) := sum_union_inter
    exact (le_add_of_nonneg_right (sum_nonneg (s:=(b a) ∩ s.biUnion b)
      (fun j _ => hp j))).trans (hu.le.trans (add_le_add le_rfl ih))

def potential (B : Book I) (w : I → ℚ) : ℚ := ∑ z ∈ B,miss w z.2

theorem nn_potential (hw : unitRange w) (B : Book I) :
    0 ≤ potential B w := sum_nonneg fun _ _ => miss_nn hw _

theorem pot_linear (w : I → ℚ) (h : ∀ z ∈ B, valid F z) (i : I) :
    w i*potential B (toggle w i 1)+(1-w i)*potential B (toggle w i 0) =
      potential B w := by
  unfold potential
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ hz => miss_linear _ (h _ hz).1 _

def safe (B : Book I) (w : I → ℚ) :=
  ∀ z ∈ B, ∃ X ∈ z.2, ∀ i ∈ X, w i ≠ 0

instance safeDec (B : Book I) (w : I → ℚ) : Decidable (safe B w) := by
  unfold safe
  infer_instance

theorem safe_budget (hw : unitRange w) (h : ¬safe B w) : 1 ≤ potential B w := by
  unfold safe at h
  push Not at h
  obtain ⟨z,hz,h⟩ := h
  rw [← broken h]
  exact single_le_sum (f:=fun u : Record I => miss w u.2)
    (fun a _ => miss_nn hw _) hz

variable [QCode I]

theorem list_price (hb : bounded F k) (hd : 0<d) (h : ℕ) (hm : 0<m) (C : Finset I) :
    potential (listAt F k d h m C) (fun _ => frac d) ≤ frac m := by
  let w : I → ℚ := fun _ => frac d
  have hw : unitRange w := fun _ => ⟨frac_nn _,frac_one hd⟩
  induction h generalizing m C with
  | zero => simpa [listAt,potential] using frac_nn m
  | succ h ih =>
    rw [listAt]
    split
    · simpa [potential,empty_miss] using frac_nn m
    split
    next hlarge =>
      rw [potential,sum_singleton]
      exact miss_small hd hm (arm_bound hb) hlarge
    next hsmall =>
      let t := hull (arms F C)
      have hl : t.card ≤ tries k d m*k := (hull_card (arm_bound hb)).trans
        (Nat.mul_le_mul_right _ (Nat.le_of_not_ge hsmall))
      let p : Record I → ℚ := fun z => miss w z.2
      let v := nextTol k d m
      have hp : ∀ i ∈ t, potential (listAt F k d h v (insert i C)) w ≤ frac v :=
        fun i _ => ih (next_pos _ _ hm) _
      refine (pricing_union t _ p (fun z => miss_nn hw _)).trans
        ((sum_le_sum hp).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (frac_nn v)).trans
        (children_sum _ _ hm)

end Tickets
