import ST.Survive
/-! Prices are signed. The promise on a deleted set uses the sum of
the same individual prices that are used by the partition argument. -/
namespace ST
open KSum Deal Local
noncomputable section
variable {I R M V : Type} [DecidableEq I] {g g' : LiveSet V I} {s : Sheet V R}
    {D F : Finset I} {u : Mode I R} {m : Family I R M} {r : R} {out : M → Outcome}
    {c : R → ℝ}

def base (s : Sheet V R) (g : LiveSet V I) (c : R → ℝ) (i : I) :=
  ∑ r ∈ s.rows, if i ∈ users s g r then (inv (pop s g r):ℝ) * c r else 0

def billed (s : Sheet V R) (g : LiveSet V I) (c : R → ℝ) :=
  ∑ r ∈ s.rows, if (users s g r).Nonempty then c r else 0

def gross (s : Sheet V R) (g : LiveSet V I) (c : R → ℝ) :=
  ∑ r ∈ s.rows, H (pop s g r) * c r

def potential (s : Sheet V R) (g : LiveSet V I) (m : Family I R M) (c : R → ℝ) :=
  gross s g c - ∑ k ∈ m.live, (m.spec k).cutback s g c

def loss (s : Sheet V R) (g : LiveSet V I) (D : Finset I) (r : R) :=
  (users s g r ∩ D).card

theorem base_sum (s : Sheet V R) (g : LiveSet V I) (c : R → ℝ) (D : Finset I) :
    ∑ i ∈ D, base s g c i =
      ∑ r ∈ s.rows, (loss s g D r:ℝ) * ((inv (pop s g r):ℝ)*c r) := by
  unfold base loss
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_mask,Finset.inter_comm]

theorem sum_base (s : Sheet V R) (g : LiveSet V I) (c : R → ℝ) :
    ∑ i ∈ g.used, base s g c i = billed s g c := by
  rw [base_sum,billed]
  apply Finset.sum_congr rfl
  intro r _
  rw [loss,Finset.inter_eq_left.mpr (users_sub ..),←mul_assoc,pop]
  split
  · rename_i h
    have t : ((users s g r).card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
    simp [inv,t]
  rename_i h
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

namespace Mode
def levy (u : Mode I R) (s : Sheet V R) (g : LiveSet V I) (c : R → ℝ) (i : I) :=
  ∑ r ∈ u.area, if i ∈ users s g r \ u.keys then
    ((u.lane r).charge u.d (pop s g r):ℝ)*c r else 0

def due (u : Mode I R) (s : Sheet V R) (g : LiveSet V I) (c : R → ℝ) (i : I) :=
  let v := u.entries s g c
  if 0 < f u.d v then
    (if i = u.id .a then payA u.d v else 0) + (if i = u.id .c then payC u.d v else 0) -
    (if i ∈ u.keys then f u.d v else 0) -
    (if i ∈ u.guard then f u.d v else 0) -
    u.levy s g c i
  else 0

theorem levy_sum (u : Mode I R) (s : Sheet V R) (g : LiveSet V I) (c : R → ℝ) (D : Finset I) :
    ∑ i ∈ D, u.levy s g c i =
    ∑ r ∈ u.area, ((D ∩ (users s g r \ u.keys)).card:ℝ) *
      (((u.lane r).charge u.d (pop s g r):ℝ)*c r) := by
  unfold levy;rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => sum_mask .. 

theorem levy_nn (u : Mode I R) (g : LiveSet V I) (hc : ∀ r ∈ u.area, 0 ≤ c r) (D : Finset I) :
    0 ≤ ∑ i ∈ D, u.levy s g c i := by
  rw [levy_sum]
  exact Finset.sum_nonneg fun r hr => mul_nonneg (by positivity)
    (mul_nonneg (by exact_mod_cast Lane.charge_nn ..) (hc r hr))

theorem sum_levy (a : Valid s g u) (c : R → ℝ) :
    ∑ i ∈ g.used, u.levy s g c i = u.entries s g c .tax := by
  rw [levy_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have v := Lane.tax_total (a.proper hr) u.d
  have eq : (users s g r \ u.keys).card = pop s g r - (u.lane r).core := by
    rw [pop,partition_count (users s g r) u.keys,a.count hr,Nat.add_sub_cancel]
  rw [Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans (users_sub ..)),eq,←mul_assoc]
  exact congrArg (· * c r) (show (↑(pop s g r - (u.lane r).core:ℕ):ℝ) *
    (Lane.charge _ _ _:ℝ) = (Lane.unit _ _ _ _ .tax:ℝ) by exact_mod_cast v)

theorem due_sum (a : Valid s g u) (c : R → ℝ) (D : Finset I)
    (p : 0 < u.cutback s g c) :
    ∑ i ∈ D, u.due s g c i = extraBid u.d (u.entries s g c) (u.flags D)
        - (↑(D ∩ u.guard).card:ℝ) * u.cutback s g c - ∑ i ∈ D, u.levy s g c i := by
  unfold cutback at *
  simp only [due,p,ite_true,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',
    sum_mask,extraBid,flags_count a.unique]
  simp only [flags,decide_eq_true_eq]

theorem due_zero (h : ¬0 < u.cutback s g c) (D : Finset I) :
    ∑ i ∈ D, u.due s g c i = 0 := by
  unfold cutback at h
  simp [due,h]

theorem due_total (a : Valid s g u) (c : R → ℝ) :
    0 ≤ ∑ i ∈ g.used, u.due s g c i := by
  by_cases p : 0 < u.cutback s g c
  · rw [due_sum a c g.used p,Finset.inter_eq_right.mpr a.guard_sub,sum_levy a,extraBid,
      flags_count a.unique,ite_eq_left (show (u.flags g.used).a from decide_eq_true a.a),
      ite_eq_left (show (u.flags g.used).c from decide_eq_true a.c),allocation,amount]
    have k : (g.used ∩ u.keys).card ≤ 4 := by
      apply (Finset.card_le_card Finset.inter_subset_right).trans
      exact Finset.card_image_le.trans (by decide : roles.card ≤ 4)
    have z : (↑(g.used ∩ u.keys).card:ℝ) + u.guard.card ≤ (u.d:ℝ)+1 := by
      exact_mod_cast (show (g.used ∩ u.keys).card + u.guard.card ≤ u.d+1 by have := a.fee;omega)
    unfold cutback at *
    linarith [mul_le_mul_of_nonneg_right z p.le]
  exact le_of_eq (due_zero p _).symm
end Mode

def bid (s : Sheet V R) (g : LiveSet V I) (m : Family I R M) (c : R → ℝ) (i : I) :=
  base s g c i + ∑ k ∈ m.live, (m.spec k).due s g c i

theorem bid_total (h : Valid s g m) (c : R → ℝ) :
    billed s g c ≤ ∑ i ∈ g.used, bid s g m c i := by
  simp only [bid,Finset.sum_add_distrib,sum_base]
  rw [Finset.sum_comm]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k hk => Mode.due_total (h.mode k hk) c)

end
end ST
