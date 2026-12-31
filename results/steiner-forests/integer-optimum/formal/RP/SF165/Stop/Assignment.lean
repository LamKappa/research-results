import RP.SF165.Stop.Slots

/-! Each microcopy takes a cell of minimum weighted overlap with
earlier copies. Collisions are charged only when they cause a deficit. -/

namespace R65.Stop.Units
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [DecidableEq V] {s b : Finset V} {l : List W} {w : W}
    {a : W → Finset V} {p : V → ℚ} {v : V} {d : V → ℕ} {c : ℚ}

variable {r : Row W} {j : Cell}

theorem assign_ids (a : W → Finset V) (p : V → ℚ)
    (l : List W) (j : Cell) : ∀ w ∈ assign a p l j, w ∈ l := by
  induction l with
  | nil => simp [assign]
  | cons w l ih =>
    intro v hv
    rw [assign,List.foldr_cons,issue,place] at hv
    split at hv
    next he =>
      subst j
      rcases List.mem_cons.mp hv with rfl|hh
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih _ hh)
    exact List.mem_cons_of_mem _ (ih _ hv)

theorem assign_prices (a : W → Finset V) (p : V → ℚ) (f : W → ℚ) (l : List W) :
    ∑ j, total f (assign a p l j) = total f l := by
  induction l with
  | nil => simp [assign,total]
  | cons w l ih =>
    change (∑ i, total f (place (assign a p l) (slot a p (assign a p l) w) w i)) = _
    rw [place_sum _ _ _ (total f),ih,charge_cons,charge_cons]
    ring

theorem assign_count (a : W → Finset V) (p : V → ℚ) (l : List W) (v : V) :
    ∑ j, count a (assign a p l j) v = count a l v := by
  induction l with
  | nil => simp [assign,count]
  | cons w l ih =>
    change (∑ i, count a (place (assign a p l) (slot a p (assign a p l) w) w i) v) = _
    rw [place_count _ _ _ (fun l' => count a l' v) (if v ∈ a w then 1 else 0)
      (cons a _ w v),ih,cons]

def occupied (a : W → Finset V) (r : Row W) (v : V) :=
  univ.filter fun j => v ∈ covered a (r j)

theorem present (hv : v ∈ covered a l) : 1 ≤ count a l v := by
  obtain ⟨w,hw,hh⟩ := in_covered.mp hv
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hw,decide_eq_true hh⟩)

theorem at_most (a : W → Finset V) (p : V → ℚ) (l : List W) (v : V) :
    (occupied a (assign a p l) v).card ≤ count a l v := by
  rw [← assign_count a p l v]
  let R := assign a p l
  calc
    _ = ∑ _j ∈ occupied a R v, (1:ℕ) := by simp [R]
    _ ≤ ∑ j ∈ occupied a R v, count a (R j) v :=
      sum_le_sum fun _ hj => present (mem_filter.mp hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem overlap_total (a : W → Finset V) (p : V → ℚ) (r : Row W) (s : Finset V) :
    ∑ j, mass p (s ∩ covered a (r j)) = ∑ v ∈ s, ((occupied a r v).card:ℚ)*p v := by
  have he (j : Cell) : mass p (s ∩ covered a (r j)) =
      ∑ v ∈ s, if v ∈ covered a (r j) then p v else 0 := by
    rw [sum_ite_mem]; rfl
  rw [sum_congr rfl (fun j _ => he j),sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem slot_low (hp : ∀ v ∈ a w, 0 ≤ p v)
    (hn : ∀ v ∈ a w, (occupied a r v).card ≤ visits) :
    overlap a p r w (slot a p r w) ≤ Cfg.h * mass p (a w) := by
  have he : ∀ j ∈ univ, overlap a p r w (slot a p r w) ≤ overlap a p r w j :=
    fun _ hj => (R67.ForestDP.minimum _ _ _).2.2 _ (mem_serial.mpr hj)
  have hm := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,counted] at hm
  apply (mul_le_mul_iff_right₀ (show (0:ℚ) < seats by exact_mod_cast seats_pos)).mp
  refine le_trans hm ?_
  unfold overlap
  rw [overlap_total,mass,mul_sum,mul_sum]
  apply sum_le_sum
  intro v hv
  rw [← mul_assoc,mul_comm (seats:ℚ)]
  exact mul_le_mul_of_nonneg_right ((show ((occupied a r v).card:ℚ) ≤ visits by
    exact_mod_cast hn v hv).trans spare_room) (hp _ hv)

end
end R65.Stop.Units
