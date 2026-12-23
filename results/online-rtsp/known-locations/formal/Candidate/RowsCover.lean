import Candidate.Slopes
namespace OnlineRTSP.Deterministic

def discountFactor (X : Rat) :=
  min (25/100) (max 0 (max (56/100*X-44/1000)
    (max (67/100*X-76/1000) (68/100*X-795/10000))))

def Kfunc (X : Rat) := max (1407/1000) (173/100-68/100*X)

def rawAt (a : Row) (p X : Rat) := a.intercept + a.slope*p - a.discount*X

def Dominates (table : List Row) (p X price : Rat) :=
  ∃ a ∈ table, price ≤ rawAt a p X

theorem Dominates.weaken {table : List Row} {p X v w : Rat}
    (a : Dominates table p X v) (le : w ≤ v) : Dominates table p X w := by
  obtain ⟨u,m,h⟩ := a
  exact ⟨u,m,Rat.le_trans le h⟩

theorem discount_nn (X : Rat) : 0 ≤ discountFactor X := by unfold discountFactor;grind

theorem discount_wide (X : Rat) :
    min (25/100) (67/100*X-76/1000) ≤ discountFactor X := by
  unfold discountFactor;grind

theorem discount_slim (X : Rat) :
    min (2/10) (56/100*X-44/1000) ≤ discountFactor X := by
  unfold discountFactor;grind

theorem two_rows {l : List (Row × Rat)} {v : Row × Rat} (p X cap uplift fraction : Rat)
    (m : v ∈ l) :
    Dominates (l.flatMap (discountRows cap uplift fraction)) p X
      (v.1.intercept+v.1.slope*p-min cap (fraction*X-uplift)*sq v.2) := by
  unfold Dominates
  by_cases g : cap ≤ fraction*X-uplift
  · have eq : min cap (fraction*X-uplift)=cap := by grind
    refine ⟨_,List.mem_flatMap.mpr ⟨v,m,List.mem_cons_self ..⟩,?_⟩
    rw [eq];simp only [rawAt];grind
  · have eq : min cap (fraction*X-uplift)=fraction*X-uplift := by grind
    refine ⟨_,List.mem_flatMap.mpr ⟨v,m,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩,?_⟩
    rw [eq];simp only [rawAt];grind

theorem ordinary_covers {p : Rat} (l : 0 ≤ p) (h : p ≤ 28/100) (X : Rat) :
    Dominates ordinary p X (curve p) := by
  obtain ⟨v,m,_,_,ch⟩ := ordinary_covered l h
  have u : v.1 ∈ ordinary := List.mem_map.mpr ⟨v,m,rfl⟩
  refine ⟨v.1,u,?_⟩
  have k := (ordinary_good u).2.1
  rw [rawAt,k];grind

theorem old_covers {p : Rat} (l : 0 ≤ p) (h : p ≤ 28/100) (X : Rat) :
    Dominates oldRows p X (curve p-discountFactor X*sq p) := by
  obtain ⟨v,m,nn,ep,ch⟩ := ordinary_covered l h
  refine (two_rows p X (2/10) (44/1000) (56/100) m).weaken ?_
  have a := Rat.mul_le_mul_of_nonneg_right (discount_slim X) (sq_nn v.2)
  have b : sq v.2 ≤ sq p := by
    have w := Rat.mul_nonneg (show 0 ≤ p-v.2 by grind) (show 0 ≤ p+v.2 by grind)
    unfold sq;grind
  have c := Rat.mul_le_mul_of_nonneg_left b (discount_nn X)
  grind

theorem tangent_charge (k X p : Rat) (j : Nat) (near : j=0 → p ≤ step) :
    let q := tangentNode k j
    tangentAt k X (sample j) p + 2/100000 ≤
      q.1.intercept+q.1.slope*p-X*sq q.2 := by
  by_cases e : j=0
  · subst j
    have n := near rfl
    have b := curve_origin.2
    have c : sample 0=0 := by simp [sample]
    simp only [tangentAt,tangentNode,c,ite_true,node]
    unfold step at n
    rw [b]
    unfold sq;grind
  · simp only [tangentAt,tangentNode,e,ite_false,node]
    unfold sq;grind

theorem tangent_covers {p k cap uplift fraction : Rat} (X : Rat)
    (l : 0 ≤ p) (h : p ≤ 28/100) (hk : 0 ≤ k) (hc : cap ≤ 25/100)
    (disc : min cap (fraction*X-uplift) ≤ discountFactor X) :
    Dominates (tangentRows k cap uplift fraction) p X (curve p-discountFactor X*sq p) := by
  obtain ⟨j,u,n,a⟩ := tangent_grid hk (q:=min cap (fraction*X-uplift)) (by grind) l h
  let v := tangentNode k j
  have e := tangent_charge k (min cap (fraction*X-uplift)) p j n
  have dd := Rat.mul_le_mul_of_nonneg_right disc (sq_nn p)
  have m : v ∈ ((List.range 49).map (tangentNode k) ++ [extension]) :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩))
  apply (two_rows p X cap uplift fraction m).weaken
  exact Rat.le_trans (Rat.le_trans (by grind) a) e

theorem narrow_covers {p : Rat} (l : 0 ≤ p) (h : p ≤ 28/100) (X : Rat) :
    Dominates narrow p X (curve p-discountFactor X*sq p) :=
  tangent_covers X l h (by grind) (by grind) (discount_slim X)

theorem wide_covers {p : Rat} (l : 0 ≤ p) (h : p ≤ 28/100) (X : Rat) :
    Dominates wideRows p X (curve p-discountFactor X*sq p) :=
  tangent_covers X l h (by grind) (by grind) (discount_wide X)

end OnlineRTSP.Deterministic
