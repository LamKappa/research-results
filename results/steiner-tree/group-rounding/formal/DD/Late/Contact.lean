import DD.Late.Real
import DD.Budget.Shift
/-! The maximal attainable contact sets are chosen using geometry alone.
They include every path used for a lower bound. A first contact precedes
any shortening on that path. -/
namespace DD.Late
open KSum Twig Finset Budget
noncomputable section
variable {V : Type}

def step (i j : BTree V) (a b : ℝ) :=
  if inner i then (if inner j then a else DD.reduced a (floorLeaf i a) b) else 0

def distance : BTree V → ℝ
  | .tip _ => 0
  | .fork _ i a j b =>
    min (step i j a b+distance i) (step j i b a+distance j)

variable {i j t : BTree V} {a b d : ℝ} {v : V}

theorem step_nn (i j : BTree V) (ha : 0 ≤ a) (b : ℝ) : 0 ≤ step i j a b := by
  unfold step;split_ifs <;> first | exact ha | exact le_rfl | exact reduced_nonneg ..

theorem step_le (i j : BTree V) (ha : 0 ≤ a) (b : ℝ) : step i j a b ≤ a := by
  unfold step;split_ifs <;> first | exact ha | exact le_rfl | exact reduced_le ha ..

theorem step_ok (hi : Inner i) (j : BTree V) (a b : ℝ) :
    Twig.Step i j a b (step i j a b) := by
  cases i with
  | tip => exact (False.elim hi)
  | fork =>
    cases j with
    | fork => exact Or.inl le_rfl
    | tip u => exact Or.inr ⟨hi,⟨u,rfl⟩,le_rfl⟩

theorem distance_nn (h : t.Nonneg) : 0 ≤ distance t := by
  induction t with
  | tip => exact le_rfl
  | fork v i a j b l r =>
    exact le_min (add_nonneg (step_nn _ _ h.2.1 _) (l h.1))
      (add_nonneg (step_nn _ _ h.2.2.2 _) (r h.2.2.1))

theorem distance_le (h : t.Nonneg) : distance t ≤ t.near := by
  induction t with
  | tip => exact le_rfl
  | fork v i a j b l r =>
    exact min_le_min (add_le_add (step_le _ _ h.2.1 _) (l h.1))
      (add_le_add (step_le _ _ h.2.2.2 _) (r h.2.2.1))

theorem first_l (h : (.fork v i a j b : BTree V).Nonneg) :
    distance (.fork v i a j b) ≤ a + distance i :=
  (min_le_left ..).trans (add_le_add (step_le i j h.2.1 b) le_rfl)
theorem first_r (h : (.fork v i a j b : BTree V).Nonneg) :
    distance (.fork v i a j b) ≤ b + distance j :=
  (min_le_right ..).trans (add_le_add (step_le j i h.2.2.2 a) le_rfl)

variable [DecidableEq V]
def reach : BTree V → ℝ → Finset V
  | .tip u,d => if 0 ≤ d then {u} else ∅
  | .fork _ i a j b,d => reach i (d-step i j a b) ∪ reach j (d-step j i b a)

theorem reach_sub (t : BTree V) (d) : reach t d ⊆ labels t := by
  induction t generalizing d with
  | tip v => rw [reach,labels_tip];split;exact Subset.refl _;exact empty_subset _
  | fork v i a j b l r =>
    rw [reach,labels_fork]
    exact union_subset_union (l _) (r _)

theorem reach_mono (t : BTree V) : Monotone (reach t) := by
  induction t with
  | tip v =>
    intro x y le
    by_cases h : 0 ≤ x
    · simp [reach,h,h.trans le]
    · simp [reach,h]
  | fork v i a j b l r =>
    intro x y le;rw [reach,reach]
    exact union_subset_union (l (sub_le_sub_right le _)) (r (sub_le_sub_right le _))

theorem reach_iff (t : BTree V) (d : ℝ) :
    (reach t d).Nonempty ↔ distance t ≤ d := by
  induction t generalizing d with
  | tip v => by_cases h : 0 ≤ d <;> simp [reach,distance,h]
  | fork v i a j b l r =>
    rw [reach,distance,union_nonempty,l,r,min_le_iff]
    exact or_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith)

theorem reach_simple (t : BTree V) (b : ℝ) :
    Simple (fun x => reach t (b-x)) := by
  induction t generalizing b with
  | tip v =>
    simpa only [reach,sub_nonneg] using
      (Simple.cut b (Simple.const ({v} : Finset V)) (Simple.const ∅))
  | fork v i a j c l r =>
    have z := (l (b-step i j a c)).zip (r (b-step j i c a)) (fun S T => S ∪ T)
    convert z using 1
    funext y;rw [reach,sub_right_comm b y,sub_right_comm b y]

theorem real (t : BTree V) (ht : Inner t) (S : Finset V)
    (d : ℝ) (haveOne : ¬Disjoint (reach t d) S) :
    ∃ r ≤ d, Active S t r := by
  induction t generalizing d with
  | tip => exact False.elim ht
  | fork v i a j b left right =>
    rw [reach,disjoint_union_left,not_and_or] at haveOne
    rcases haveOne with l|r
    · cases i with
      | tip u =>
        simp only [step,inner,Bool.false_eq_true,ite_false,sub_zero,reach] at l
        split at l <;> rename_i e
        · exact ⟨0,e,.left (by simpa using l)⟩
        · simp at l
      | fork v₁ l₁ p r₁ q =>
        obtain ⟨x,u,k⟩ := left trivial _ l
        exact ⟨_,by linarith,.downL (step_ok (i:=.fork v₁ l₁ p r₁ q) trivial j a b) k⟩
    · cases j with
      | tip u =>
        simp only [step,inner,Bool.false_eq_true,ite_false,sub_zero,reach] at r
        split at r <;> rename_i e
        · exact ⟨0,e,.right (by simpa using r)⟩
        · simp at r
      | fork v₁ l₁ p r₁ q =>
        obtain ⟨x,u,k⟩ := right trivial _ r
        exact ⟨_,by linarith,.downR (step_ok (i:=.fork v₁ l₁ p r₁ q) trivial i b a) k⟩

theorem station (h : t.Nonneg) (inn : Inner t) {S : Finset V} {R : ℝ} (sz : t.cost ≤ R)
    (m : wet S t) (touch : ¬ Disjoint (reach t d) S) :
    (table R S t).wait ≤ d := by
  obtain ⟨_,small,u⟩ := real _ inn _ _ touch
  exact (u.bound h sz m).trans small

end
end DD.Late
