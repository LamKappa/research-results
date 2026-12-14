import RealT4.Threshold

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered RealT4.Probability

/-- A step function with one possible jump per original position. -/
def partialSum (d : ℕ) (xs : List Pt) (w : Pt → ℕ) (j : ℕ) :=
  total xs (fun p => if ordinal d p < j then w p else 0)

theorem partial_step (d : ℕ) (xs : List Pt) (hn : xs.Nodup)
    (hv : ∀ x ∈ xs, fine d x) (w : Pt → ℕ) (j : ℕ) :
    partialSum d xs w (j+1) = partialSum d xs w j +
      if locate d j ∈ xs then w (locate d j) else 0 := by
  unfold partialSum
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    have e := ordinal_eq (j:=j) (hv x (by simp))
    rw [total_cons,total_cons,ih hn (fun y hy => hv y (by simp [hy]))]
    by_cases he : x=locate d j
    · subst x
      rw [locateRound]
      simp [hne,add_comm]
    · have ho := mt e.mp he
      simp only [List.mem_cons,Ne.symm he,false_or]
      split_ifs <;>omega

def degreeTest (g : Grid) (a : Axis) (r : Window) (p : ℕ) (t : ℝ) (j : ℕ) :=
  decide (65536*density g a r t j ≤ (p-1)*prefixSize g r j)

def heavyIndex (h : ℕ) (g : Grid) (a : Axis) (r : Window) (t : ℝ) :=
  Search.seek h (area g) (degreeTest g a r (count g r) t)
def safePosition (d j : ℕ) := if j<d*d then locate d j else bot
def heavy (h : ℕ) (g : Grid) (a : Axis) (r : Window) (t : ℝ) :=
  safePosition (side g) (heavyIndex h g a r t)

variable {g : Grid} {a : Axis} {r : Window} {t : ℝ} {h : ℕ}

theorem safePosition_fine {d : ℕ} (hd : 0 < d) (j : ℕ) : fine d (safePosition d j) := by
  rw [safePosition]
  split
  · exact inSquare (by assumption)
  · exact ⟨hd,hd⟩

theorem heavy_fine (v : OK g a r) (h : ℕ) (t : ℝ) :
    fine (side g) (heavy h g a r t) :=
  safePosition_fine (Nat.zero_lt_of_lt v.left.1.1) _

theorem heavy_transition (s : Selected g a r t) (hs : area g < 2^h) :
    let j := heavyIndex h g a r t
    j < area g ∧
      65536*density g a r t j ≤ (count g r-1)*prefixSize g r j ∧
      (count g r-1)*prefixSize g r (j+1) < 65536*density g a r t (j+1) := by
  have h₀ : degreeTest g a r (count g r) t 0=true := by
    simp [degreeTest]
  have h₁ : degreeTest g a r (count g r) t (area g)=false := by
    rw [degreeTest,density_full,prefix_full]
    apply decide_eq_false
    exact not_le.mpr ((Nat.mul_lt_mul_of_pos_right
      (Nat.sub_lt s.positive (by decide : 0<1)) s.positive).trans_le s.dense)
  obtain ⟨hi,hj,hk⟩ := Search.transition _ hs h₀ h₁
  exact ⟨hi,of_decide_eq_true hj,lt_of_not_ge (of_decide_eq_false hk)⟩

theorem heavy_ok (s : Selected g a r t) (hs : area g < 2^h) :
    heavy h g a r t ∈ members g r ∧
    count g r ≤ 65536*degree g a r t (heavy h g a r t) := by
  let j := heavyIndex h g a r t
  obtain ⟨hi,h₀,h₁⟩ := heavy_transition s hs
  have stepD : density g a r t (j+1)=density g a r t j +
      if locate (side g) j ∈ members g r then degree g a r t (locate (side g) j) else 0 :=
    partial_step _ _ (members_nd g r) (fun _ he => within he) _ j
  have stepP : prefixSize g r (j+1)=prefixSize g r j +
      if locate (side g) j ∈ members g r then 1 else 0 :=
    upto_step _ _ (members_nd g r) (fun _ he => within he) j
  change (count g r-1)*prefixSize g r (j+1)<65536*density g a r t (j+1) at h₁
  change 65536*density g a r t j≤ (count g r-1)*prefixSize g r j at h₀
  rw [stepD,stepP] at h₁
  unfold area at hi
  rw [heavy,safePosition,ite_eq_left hi]
  by_cases hx : locate (side g) j ∈ members g r
  · rw [ite_eq_left hx,ite_eq_left hx,Nat.mul_add, Nat.mul_one] at h₁
    exact ⟨hx,by change _ ≤ 65536*degree g a r t (locate (side g) j); omega⟩
  · rw [ite_eq_right hx,ite_eq_right hx,Nat.add_zero,Nat.add_zero] at h₁
    exact (not_lt.mpr h₀ h₁).elim

end RealT4.Det
