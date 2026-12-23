import Candidate.RowsCover
namespace OnlineRTSP.Deterministic

theorem below_parabola {x : Rat} (h : x ≤ 28/100) :
    curve x ≤ 16505/10000*sq x + 48/100000 := by
  have onPiece (l r : Rat) (lo : l ≤ x) (hi : x ≤ r) : 0 ≤ (x-l)*(r-x) :=
    Rat.mul_nonneg (by grind) (by grind)
  unfold curve initial sq
  by_cases a : x ≤ 14/100
  · have eq (k : Rat) (u : x ≤ k) : positive (x-k)=0 := by unfold positive;grind
    rw [eq _ a,eq (21/100) (by grind),eq (27/100) (by grind)]
    have s := sq_nn (1270842*x-80083)
    unfold sq at s;grind
  have u : positive (x-14/100)=x-14/100 := by unfold positive;grind
  rw [u]
  by_cases b : x ≤ 21/100
  · have e : positive (x-21/100)=0 := by unfold positive;grind
    have f : positive (x-27/100)=0 := by unfold positive;grind
    have w := onPiece (14/100) (21/100) (by grind) b
    rw [e,f];grind
  have v : positive (x-21/100)=x-21/100 := by unfold positive;grind
  rw [v]
  by_cases c : x ≤ 27/100
  · have e : positive (x-27/100)=0 := by unfold positive;grind
    have w := onPiece (21/100) (27/100) (by grind) c
    rw [e];grind
  have f : positive (x-27/100)=x-27/100 := by unfold positive;grind
  have w := onPiece (27/100) (28/100) (by grind) h
  rw [f];grind

theorem rebate_bound {p : Rat} (h : p ≤ 28/100) (X : Rat) :
    curve p-discountFactor X*sq p ≤ Kfunc X*sq p+48/100000 := by
  have a := below_parabola h
  have c : 16505/10000 ≤ Kfunc X + discountFactor X := by
    unfold Kfunc discountFactor
    grind
  have y := Rat.mul_le_mul_of_nonneg_right c (sq_nn p)
  grind

theorem grid_near {u : Rat} (l : 0 ≤ u) (h : u ≤ 1) :
    ∃ j : Nat, j ≤ 48 ∧ sq ((j:Rat)/48-u) ≤ sq (1/96) := by
  obtain ⟨j,n,lo,hi⟩ := near_ordinary (x:=28/100*u) (by grind) (by grind)
  rw [adjacent] at hi
  unfold sample step at lo hi
  by_cases k : (j:Rat)/48-u ≥ -(1/96)
  · have a : 0 ≤ 1/96-((j:Rat)/48-u) := by grind
    have b : 0 ≤ 1/96+((j:Rat)/48-u) := by grind
    have := Rat.mul_nonneg a b
    exact ⟨j,by omega,by unfold sq;grind⟩
  · have a : 0 ≤ 1/96-(((j:Rat)+1)/48-u) := by grind
    have b : 0 ≤ 1/96+(((j:Rat)+1)/48-u) := by grind
    have := Rat.mul_nonneg a b
    refine ⟨j+1,by omega,?_⟩
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    unfold sq;grind

theorem closest_quadratic {p X b : Rat} (near : sq (b-2*Kfunc X*p) ≤ sq (1/96)) :
    Dominates (quadraticPair b) p X (Kfunc X*sq p+48/100000) := by
  by_cases h : 173/100-68/100*X ≤ 1407/1000
  · have k : Kfunc X = 1407/1000 := by unfold Kfunc;grind
    refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),?_⟩
    rw [k] at near ⊢
    simp only [rawAt];unfold sq at *;grind
  · let K := Kfunc X
    have a : 1407/1000 ≤ K := by unfold K Kfunc;grind
    have pos : 0 < 4*K := by grind
    have k : 173/100-68/100*X = K := by unfold K Kfunc;grind
    have aux := sq_nn (b*(K-1435/1000))
    have e : K*sq p+48/100000 ≤
        5/10000+(K-2*(1435/1000))* (sq b/(4*sq (1435/1000)))+b*p := by
      apply Rat.le_of_mul_le_mul_left _ pos
      change sq (b-2*K*p) ≤ _ at near
      unfold sq at *
      grind
    refine ⟨_,List.mem_cons_self ..,?_⟩
    simp only [rawAt]
    refine Rat.le_trans e ?_
    rw [←k]
    grind

theorem quadratic_covers {p X : Rat} (l : 0 ≤ p) (h : p ≤ 28/100) (n : 0 ≤ X) :
    Dominates quadraticRows p X (curve p-discountFactor X*sq p) := by
  have k : 0 ≤ Kfunc X ∧ Kfunc X ≤ 173/100 := by unfold Kfunc;grind
  have lo := Rat.mul_nonneg k.1 l
  have hi := Rat.mul_le_mul_of_nonneg_right k.2 l
  obtain ⟨j,d,e⟩ := grid_near (u:=2*Kfunc X*p) (by grind) (by grind)
  obtain ⟨a,u,b⟩ := closest_quadratic e
  refine ⟨a,List.mem_append.mpr (.inl ?_),Rat.le_trans (rebate_bound h X) b⟩
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),u⟩

theorem main_covers (w : Bool) {p X : Rat} (l : 0 ≤ p) (h : p ≤ 28/100) (n : 0 ≤ X) :
    Dominates (mainRows w) p X (curve p-discountFactor X*sq p) := by
  cases w
  · exact quadratic_covers l h n
  · exact wide_covers l h X

end OnlineRTSP.Deterministic
