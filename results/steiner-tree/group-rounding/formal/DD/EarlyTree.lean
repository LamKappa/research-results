import DD.Early
import DD.Orient

namespace DD.Early
open KSum Finset
noncomputable section
variable {V : Type} [DecidableEq V]

structure Pair where
  paid : ℝ
  carry : ℝ

def slack (t : BTree V) (w : ℝ) := remain t.near w

def quote (U : Finset V) : BTree V → ℝ → Pair
  | .tip v,w => ⟨if v ∈ U then w else 0,0⟩
  | .fork _ i a j b,w =>
    let l := quote U i a
    let r := quote U j b
    let z := signal (j.rep ∉ U) (a+i.near) (slack i a) (slack j b)
      i.near j.near l.carry r.carry
    ⟨l.paid + r.paid + spend (i.rep ∉ U) w z,remain z w⟩

variable {U : Finset V} {t : BTree V} {w R : ℝ}

theorem quote_bound (R : ℝ) (U : Finset V) (sort : Twig.Sorted t)
    (ht : t.Nonneg) (hw : 0 ≤ w) :
    Bound ((Twig.table R U t).edge w) (t.rep ∉ U) (w+t.near) t.near
      (slack t w) (quote U t w).paid (quote U t w).carry := by
  induction t generalizing w with
  | tip v =>
    by_cases m : v ∈ U
    · simp only [Twig.table,m,ite_true,quote,BTree.rep,BTree.near]
      exact ⟨by simp [Port.edge],fun h => (h trivial).elim,fun h => (h trivial).elim,fun h => (h trivial).elim,
        le_rfl,le_max_left ..⟩
    · simp only [Twig.table,m,ite_false,quote,BTree.rep,BTree.near]
      exact ⟨min_le_left ..,fun _ => by simp [Port.edge],fun _ => by simp [Port.edge],
        fun _ h => (lt_irrefl _ h).elim,le_rfl,le_max_left ..⟩
  | fork v i a j b ih jh =>
    obtain ⟨hi,ha,hj,hb⟩ := ht
    rw [Twig.table,quote,Twig.rep_first sort,slack,Twig.near_first sort]
    exact merge (ih sort.1 hi ha) (jh sort.2.1 hj hb) hw
      (add_nonneg ha (i.near_nonneg hi))

theorem carry_range (U : Finset V) (sort : Twig.Sorted t)
    (ht : t.Nonneg) (hw : 0 ≤ w) :
    0 ≤ (quote U t w).carry ∧ (quote U t w).carry ≤ slack t w :=
  (quote_bound 0 U sort ht hw).range

theorem carry_mono {U W : Finset V} (sub : U ⊆ W) (t : BTree V) (w : ℝ) :
    (quote U t w).carry ≤ (quote W t w).carry := by
  induction t generalizing w with
  | tip => exact le_rfl
  | fork v i a j b l r =>
    simp only [quote,remain]
    apply max_le_max le_rfl
    apply sub_le_sub_right
    by_cases m : j.rep ∈ W
    · have e : ¬j.rep ∉ W := not_not.mpr m
      have y := signal_ceiling (j.rep ∉ U) (a+i.near) (slack i a) (slack j b)
        i.near j.near (quote U i a).carry (quote U j b).carry
      simpa only [signal,ite_eq_right e] using y
    · have g : j.rep ∉ U := fun h => m (sub h)
      simp only [signal,ite_eq_left m,ite_eq_left g]
      exact min_le_min le_rfl (add_le_add (l _) (r _))

theorem triggered {i j : BTree V} {a b : ℝ} {v : V}
    (sort : Twig.Sorted (.fork v i a j b)) (m : j.rep ∈ U) :
    (quote U (.fork v i a j b) w).carry = slack (.fork v i a j b) w := by
  simp only [quote,signal,m,not_true_eq_false,ite_false,slack,Twig.near_first sort]

end
end DD.Early
