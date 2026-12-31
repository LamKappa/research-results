import RP.SF167.PublicRates
namespace R67.Price.Board
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] (M : Board I) (T : Atlas)
  {A S U : Finset I} {i j : I}

theorem frozen (ha : A ⊆ M.eligible) (hi : i ∈ M.rows)
    (hs : cap (M.pref i) ≤ M.s i) : (M.act T A i).v = 0 := by
  apply (M.paid T ha hi).range.2.2.2.2.2.2 <;>
    cases he : M.pref i <;> simp only [cap,he,ite_true,ite_false,Bool.false_eq_true] at hs <;>
      unfold kind <;> rw [he] <;> simp only [chooseKind,ite_true,ite_false,Bool.false_eq_true] <;>
        split_ifs <;> first | rfl | decide | linarith [show r ≤ R from Auction.rQ]

theorem positive_response (ha : A ⊆ M.eligible) (hi : i ∈ M.eligible) (hn : M.told T A i)
    (hs : M.s i < R) : floorV ≤ (M.act T A i).v := by
  have hr := (M.paid T ha (M.sub hi)).range
  obtain ⟨hh,hp⟩ := M.signal T ha (M.sub hi) hn
  by_cases he : M.s i < r
  · exact hr.2.2.2.2.1 (by simp [kind,chooseKind,hp,he]) (M.usable_hit hi hh)
  exact (hr.2.2.2.2.2.1 (by simp [kind,chooseKind,hp,he,hs,hn,hi])).ge

def leftPrice (i : I) := ((M.base T i).g+(M.base T i).tax)*M.y i
def rightCost (j : I) :=
  (if j ∈ M.eligible then (M.base T j).tax else (M.base T j).missing)*M.y j

def term (A : Finset I) (i : I) :=
  (if i ∈ A then M.leftPrice T i else 0) -
  (if M.hit A i then M.rightCost T i else 0)

def score (A : Finset I) := ∑ i ∈ M.rows, M.term T A i
def Optimal (A : Finset I) := A ⊆ M.eligible ∧ ∀ Z ⊆ M.eligible, M.score T Z ≤ M.score T A
def winners := M.eligible.powerset.filter fun A => ∀ Z ⊆ M.eligible, M.score T Z ≤ M.score T A
def choose := M.eligible.filter fun i => ∀ A ∈ M.winners T, i ∈ A

omit [DecidableEq I] in
theorem hit_mono (hh : M.hit S i) (hs : S ⊆ A) : M.hit A i := by
  obtain ⟨j,hj,he⟩ := hh
  exact ⟨_,hs hj,he⟩

theorem right_nn (hi : i ∈ M.rows) : 0 ≤ M.rightCost T i := by
  obtain ⟨_,_,h,_,h',_⟩ := base_range T (M.prices _ hi)
  apply mul_nonneg _ (M.pos _ hi).le
  split
  · exact h
  exact h'

theorem hit_union (i : I) : M.hit (A ∪ S) i ↔ M.hit A i ∨ M.hit S i := by
  constructor
  · rintro ⟨j,hj,h⟩
    rcases mem_union.mp hj with h₁|h₁
    · exact .inl ⟨_,h₁,h⟩
    exact .inr ⟨_,h₁,h⟩
  exact fun h => h.elim (fun u => M.hit_mono u subset_union_left)
    (fun u => M.hit_mono u subset_union_right)

theorem uncross {A S : Finset I} :
    M.score T A + M.score T S ≤ M.score T (A ∩ S) + M.score T (A ∪ S) := by
  rw [score,score,score,score,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hn := M.right_nn T hi
  have ha : M.hit (A ∩ S) i → M.hit A i := fun e => M.hit_mono e inter_subset_left
  have hs : M.hit (A ∩ S) i → M.hit S i := fun e => M.hit_mono e inter_subset_right
  have h₁ : (if i ∈ A then M.leftPrice T i else 0) + (if i ∈ S then M.leftPrice T i else 0) =
      (if i ∈ A ∩ S then M.leftPrice T i else 0) + (if i ∈ A ∪ S then M.leftPrice T i else 0) := by
    simp only [mem_inter,mem_union]
    by_cases h : i ∈ A <;> by_cases h' : i ∈ S <;> simp [h,h']
  have h₂ : (if M.hit (A ∩ S) i then M.rightCost T i else 0) +
      (if M.hit (A ∪ S) i then M.rightCost T i else 0) ≤
      (if M.hit A i then M.rightCost T i else 0) + (if M.hit S i then M.rightCost T i else 0) := by
    by_cases hx : M.hit (A ∩ S) i
    · simp only [hit_union, hx,ha hx,hs hx,or_true,ite_true,le_refl]
    by_cases h : M.hit A i <;> by_cases h' : M.hit S i <;>
      simp [hit_union,hx,h,h',hn]
  unfold term
  linarith only [h₁,h₂]

theorem optimal_meet (ha : M.Optimal T A) (hs : M.Optimal T S) :
    M.Optimal T (A ∩ S) := by
  refine ⟨inter_subset_left.trans ha.1,fun U hu => ?_⟩
  linarith only [M.uncross T (A:=A) (S:=S),ha.2 U hu,hs.2 _ (union_subset ha.1 hs.1)]

theorem wins : A ∈ M.winners T ↔ M.Optimal T A := by
  simp [winners,Optimal]

/-- The unique inclusion-minimal maximizing set. With nonnegative cut
capacities it is exactly the source-reachable left set of a maximum flow. -/
theorem optimal : M.Optimal T (M.choose T) := by
  obtain ⟨U,hu,hmax⟩ := exists_max_image M.eligible.powerset (M.score T)
    (powerset_nonempty _)
  have ho : U ∈ M.winners T := (M.wins T).mpr
      ⟨mem_powerset.mp hu, fun A h => hmax A (mem_powerset.mpr h)⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image (M.winners T) Finset.card ⟨_,ho⟩
  have hh := (M.wins T).mp hs
  have he : S = M.choose T := by
    apply Subset.antisymm
    · intro i hi
      refine mem_filter.mpr ⟨hh.1 hi,fun Z hz => ?_⟩
      have hw := (M.wins T).mpr (M.optimal_meet T hh ((M.wins T).mp hz))
      have h₀ : S ∩ Z = S := eq_of_subset_of_card_le inter_subset_left (hmin _ hw)
      exact inter_subset_right (h₀.symm ▸ hi : i ∈ S ∩ Z)
    exact fun _ h => (mem_filter.mp h).2 _ hs
  exact he ▸ hh

end
end R67.Price.Board
