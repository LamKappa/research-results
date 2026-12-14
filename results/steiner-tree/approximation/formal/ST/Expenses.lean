import ST.Bid
/-! Combining disjoint financial supports, both before and after an
exchange. Rows not covered by a marked site are retained explicitly. -/
namespace ST
open KSum Deal Local
noncomputable section

variable {I R M V : Type} [DecidableEq I] {g g' : LiveSet V I} {s : Sheet V R}
    {D F : Finset I} {u : Mode I R} {m : Family I R M} {r : R} {out : M → Outcome}
    {c : R → ℝ}

theorem separated_sum (ok : Valid s g m) {b : M → ℝ} {z : R → ℝ}
    (part : ∀ k ∈ m.live, b k ≤ ∑ r ∈ (m.spec k).area, z r)
    (free : ∀ r ∈ s.rows, (∀ k ∈ m.live, r ∉ (m.spec k).area) → 0 ≤ z r) :
    ∑ k ∈ m.live, b k ≤ ∑ r ∈ s.rows, z r := by
  classical
  have e : ∑ k ∈ m.live, (∑ r ∈ (m.spec k).area, z r) =
      ∑ r ∈ m.live.biUnion (fun k => (m.spec k).area), z r := by
    refine (Finset.sum_biUnion ?_).symm
    intro k hk l hl h
    exact Finset.disjoint_left.mpr (fun _ => ok.apart k hk l hl h _)
  refine (Finset.sum_le_sum part).trans (e.le.trans ?_)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    obtain ⟨k,hk,h⟩ := Finset.mem_biUnion.mp hr
    exact (ok.mode k hk).area h
  intro r hr out
  exact free r hr fun k hk h => out (Finset.mem_biUnion.mpr ⟨k,hk,h⟩)

theorem Mode.Valid.books (a : Mode.Valid s g u) (hc : ∀ r ∈ s.rows, 0 ≤ c r) :
    Sound (u.entries s g c) :=
  many_sound (fun _ h => hc _ (a.area h))
    (fun _ h => Lane.record_sound (a.proper h) _)

theorem Mode.Valid.cost (a : Mode.Valid s g u) (hc : ∀ r ∈ s.rows, 0 ≤ c r) :
    u.cutback s g c ≤ ∑ r ∈ u.area,
      (H (pop s g r) * c r - if (users s g r).Nonempty then c r else 0) := by
  have x := (a.books hc).f_small (show 0<u.d by have := a.fee;omega)
  apply le_trans x
  change benefit (many _ _ _) .left ≤ _
  rw [benefit_many]
  refine Finset.sum_le_sum fun r hr => ?_
  have pos := (a.proper hr).pos
  rw [ite_eq_left (Finset.card_pos.mp (show 0 < (users s g r).card from pos))]
  have e := mul_le_mul_of_nonneg_right (Lane.credit_le (a.proper hr) u.d) (hc _ (a.area hr))
  simpa only [benefit,sub_mul,one_mul] using e

theorem bills (ok : Valid s g m) (hc : ∀ r ∈ s.rows, 0 ≤ c r) :
    billed s g c ≤ potential s g m c := by
  rw [potential,le_sub_comm,gross,billed,←Finset.sum_sub_distrib]
  refine separated_sum ok (fun a h => (ok.mode _ h).cost hc) ?_
  intro r hr _
  split
  · rename_i h
    exact sub_nonneg.mpr (le_mul_of_one_le_left (hc _ hr) (one_le_H (Finset.card_pos.mpr h)))
  exact sub_nonneg.mpr (mul_nonneg (H_nonneg _) (hc _ hr))

omit [DecidableEq I] in
theorem bills_nn (s : Sheet V R) (g : LiveSet V I) (hc : ∀ r ∈ s.rows, 0 ≤ c r) :
    0 ≤ billed s g c := by
  refine Finset.sum_nonneg fun i hi => ?_
  split
  · exact hc _ hi
  exact le_rfl

def surplus (s : Sheet V R) (g g' : LiveSet V I) (D : Finset I) (c : R → ℝ) (r : R) :=
  (diff (pop s g r) (pop s g' r) (loss s g D r) : ℝ) * c r

theorem normal_case (h : users s g' r = users s g r ∩ F) :
    pop s g' r ≤ pop s g r ∧
    users s g r ∩ (g.used \ F) = users s g r \ users s g' r ∧
    loss s g (g.used \ F) r = pop s g r - pop s g' r := by
  have sub : users s g' r ⊆ users s g r := by rw [h];exact Finset.inter_subset_left
  have e : users s g r ∩ (g.used \ F) = users s g r \ users s g' r := by
    rw [h]
    ext i
    simp only [mem_users,Finset.mem_inter,Finset.mem_sdiff]
    grind
  exact ⟨Finset.card_le_card sub,e,by rw [loss,e,Finset.card_sdiff_of_subset sub];rfl⟩

theorem surplus_nn (h : users s g' r = users s g r ∩ F) (hc : 0 ≤ c r) :
    0 ≤ surplus s g g' (g.used \ F) c r := by
  obtain ⟨le,_,e⟩ := normal_case h
  rw [surplus,e]
  exact mul_nonneg (by exact_mod_cast extra_nn le) hc

theorem total_extra (s : Sheet V R) (g g' : LiveSet V I) (D : Finset I) (c : R → ℝ) :
    ∑ r ∈ s.rows, surplus s g g' D c r =
    gross s g c - gross s g' c - ∑ i ∈ D, base s g c i := by
  simp only [surplus,diff,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,hm_cast,sub_mul,
    mul_assoc,Finset.sum_sub_distrib,base_sum,gross]

end
end ST
