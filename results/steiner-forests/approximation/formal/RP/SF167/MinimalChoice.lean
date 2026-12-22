import RP.SF167.MinimumClosure
namespace R67.Price.Board
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] (M : Board I) (T : Atlas)


abbrev Node (M : Board I) := ↥M.rows × Bool

def edges (x y : M.Node) :=
  x.2=false ∧ y.2=true ∧ M.arc x.1.val y.1.val
def weights (x : M.Node) :=
  if x.2 then -M.rightCost T x.1.val else
    if x.1.val ∈ M.eligible then M.leftPrice T x.1.val else 0

def extract (S : Finset M.Node) : Finset I :=
  ((S.filter fun z => z.2=false).image fun p => p.1.val) ∩ M.eligible
def extend (A : Finset I) : Finset M.Node :=
  univ.filter fun x => if x.2 then M.hit A x.1.val else x.1.val∈A

variable {A : Finset I} {S : Finset M.Node}
theorem projecting (i : ↥M.rows) :
    i.val ∈ M.extract S ↔ (i,false) ∈ S ∧ i.val ∈ M.eligible := by
  rw [extract,mem_inter]
  apply and_congr_left
  intro _
  constructor
  · intro h
    obtain ⟨⟨j,b⟩,he,hj⟩ := mem_image.mp h
    obtain ⟨hs,hb⟩ := mem_filter.mp he
    have h₁ : j=i := Subtype.ext hj
    have h₂ : b=false := hb
    subst j b
    exact hs
  intro h
  exact mem_image.mpr ⟨(i,false),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem makes_closed (A : Finset I) : Closure.Closed M.edges (M.extend A) := by
  rintro ⟨i,b⟩ hx ⟨j,c⟩ ⟨hb,hc,h⟩
  change b=false at hb
  change c=true at hc
  subst b c
  simp only [extend,mem_filter,mem_univ,true_and,Bool.false_eq_true,ite_false,ite_true] at hx ⊢
  exact ⟨i.val,hx,h⟩

theorem event (hs : Closure.Closed M.edges S) (j : ↥M.rows)
    (hh : M.hit (M.extract S) j.val) : (j,true) ∈ S := by
  obtain ⟨i,hi,h⟩ := hh
  have hu := M.sub (mem_inter.mp hi).2
  exact hs _ ((M.projecting ⟨i,hu⟩).mp hi).1 (j,true) ⟨rfl,rfl,h⟩

theorem value_split (S : Finset M.Node) :
    Closure.worth (M.weights T) S =
      ∑ i : ↥M.rows, ((if i.val ∈ M.extract S then M.leftPrice T i else 0)-
        (if (i,true)∈S then M.rightCost T i else 0)) := by
  have he : S=univ.filter (fun p => p∈S) := by rw [filter_mem_eq_inter,univ_inter]
  unfold Closure.worth
  conv_lhs => rw [he,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [M.projecting]
  simp only [weights,Bool.false_eq_true,ite_false,ite_true]
  by_cases h : (i,false)∈S <;> by_cases h' : (i,true) ∈ S <;>
    simp [h,h',sub_eq_add_neg,add_comm]

theorem worth_le (hs : Closure.Closed M.edges S) :
    Closure.worth (M.weights T) S ≤ M.score T (M.extract S) := by
  rw [M.value_split,score,←sum_coe_sort M.rows]
  apply sum_le_sum
  intro i _
  unfold term
  apply sub_le_sub le_rfl
  by_cases hh : M.hit (M.extract S) i
  · rw [ite_eq_left hh,ite_eq_left (M.event hs i hh)]
  rw [ite_eq_right hh]
  split
  · exact M.right_nn T i.property
  exact le_rfl

theorem exact_offer (ha : A⊆M.eligible) :
    Closure.worth (M.weights T) (M.extend A) = M.score T A := by
  rw [M.value_split,score,←sum_coe_sort M.rows]
  apply sum_congr rfl
  intro i _
  simp only [M.projecting]
  simp only [extend,mem_filter,mem_univ,true_and,Bool.false_eq_true,ite_false,ite_true,
    term,and_iff_left_of_imp (@ha i.val)]

variable [QCode Bool]
def close [QCode I] := M.extract (Closure.result M.edges (M.weights T))
theorem intended [QCode I] : M.close T=M.choose T := by
  let S := Closure.result M.edges (M.weights T)
  have he : Closure.Least M.edges (M.weights T) S := Closure.exact ..
  have hs : M.extract S ⊆ M.eligible := inter_subset_right
  have ht : M.Optimal T (M.extract S) := by
    refine ⟨hs,fun A ha => ?_⟩
    rw [←M.exact_offer T ha]
    exact (he.2 _ (M.makes_closed A)).1.trans (M.worth_le T he.1)
  refine Subset.antisymm ?_ (fun _ h => (mem_filter.mp h).2 _ ((M.wins T).mpr ht))
  intro i hi
  have ho := M.optimal T
  have hu : Closure.worth (M.weights T) S ≤ Closure.worth (M.weights T) (M.extend (M.choose T)) := by
    rw [M.exact_offer T ho.1]
    exact (M.worth_le T he.1).trans (ho.2 _ hs)
  have hy := (he.2 _ (M.makes_closed _)).2 hu
  have hx := hy ((M.projecting ⟨i,M.sub (hs hi)⟩).mp hi).1
  simpa [extend] using hx

end
end R67.Price.Board
