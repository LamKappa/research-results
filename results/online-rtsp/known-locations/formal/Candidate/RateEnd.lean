import Candidate.Quadratic
namespace OnlineRTSP.Deterministic

def unitPrice (head : Bool) (p X : Rat) :=
  if head then curve p-discountFactor X*sq p else curve p
def Covers (table : List Row) (head : Bool) :=
  (∀ p X, 0 ≤ p → p ≤ 28/100 → 0 ≤ X → Dominates table p X (unitPrice head p X)) ∧
  (∀ p X, 0 ≤ X → Dominates table p X (unitPrice head 0 X)) ∧
  (∀ p X, 0 ≤ X → Dominates table p X (unitPrice head (28/100) X + p-28/100))

theorem end_ordinary : Covers ordinary false := by
  refine ⟨fun _ X l h _ => ordinary_covers l h X,?_,?_⟩
  · intro p X _
    refine ⟨flatZero.1,List.mem_map.mpr ⟨flatZero,.head _,rfl⟩,?_⟩
    simp only [flatZero,node,rawAt,unitPrice,Bool.false_eq_true,ite_false];grind
  · intro p X _
    refine ⟨extension.1,List.mem_map.mpr ⟨extension,.tail _
      (List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))),rfl⟩,?_⟩
    simp only [extension,node,rawAt,unitPrice,Bool.false_eq_true,ite_false];grind

theorem end_curve {l : List (Row × Rat)} {cap uplift fraction : Rat}
    (high : extension ∈ l) (low : ∃ v ∈ l, v.2=0 ∧ v.1.slope=0 ∧ curve 0 ≤ v.1.intercept)
    (discount : ∀ X, min cap (fraction*X-uplift) ≤ discountFactor X)
    (full : ∀ p X, 0 ≤ p → p ≤ 28/100 →
      Dominates (l.flatMap (discountRows cap uplift fraction)) p X
        (curve p-discountFactor X*sq p)) :
    Covers (l.flatMap (discountRows cap uplift fraction)) true := by
  refine ⟨fun p X a b _ => full p X a b,?_,?_⟩
  · intro p X _
    obtain ⟨v,m,h,s,c⟩ := low
    refine (two_rows p X cap uplift fraction m).weaken ?_
    simp only [unitPrice,h,s,sq,ite_true];grind
  · intro p X _
    refine (two_rows p X cap uplift fraction high).weaken ?_
    have d := Rat.mul_le_mul_of_nonneg_right (discount X) (sq_nn (28/100))
    simp only [extension,node,unitPrice,ite_true];grind

theorem end_old : Covers oldRows true := by
  apply end_curve (l:=ordinaryRows) _ _ discount_slim
  · exact fun _ X a b => old_covers a b X
  · exact .tail _ (List.mem_append.mpr (.inr (.head _)))
  · exact ⟨flatZero,.head _,rfl,rfl,Rat.le_refl⟩

theorem end_tangent {k cap uplift fraction : Rat} (hk : 0 ≤ k) (hc : cap ≤ 25/100)
    (d : ∀ X, min cap (fraction*X-uplift) ≤ discountFactor X) :
    Covers (tangentRows k cap uplift fraction) true := by
  refine end_curve (l:=(List.range 49).map (tangentNode k)++[extension]) ?_ ?_ d
    (fun p X a b => tangent_covers X a b hk hc (d X))
  · exact List.mem_append.mpr (.inr (.head _))
  · have s : sample 0 = 0 := by simp [sample]
    refine ⟨tangentNode k 0,List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩)),rfl,rfl,?_⟩
    simp only [tangentNode,node,s,ite_true,sq];grind

theorem end_slim : Covers narrow true :=
  end_tangent (by grind) (by grind) discount_slim

theorem end_broad : Covers wideRows true :=
  end_tangent (by grind) (by grind) discount_wide

theorem end_quadratic : Covers quadraticRows true := by
  refine ⟨fun _ _ a b n => quadratic_covers a b n,?_,?_⟩
  · intro p X _
    have e := curve_origin.1
    let a : Row := ⟨5/10000,0,0⟩
    refine ⟨a,List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨0,
      List.mem_range.mpr (by decide),?_⟩)),?_⟩
    · simp [a,quadraticPair,sq];grind
    · simp only [a,rawAt,unitPrice,sq,ite_true];grind
  · intro p X _
    have r := rebate_bound (p:=28/100) Rat.le_refl X
    by_cases h : 173/100-68/100*X ≤ 1407/1000
    · have k : Kfunc X = 1407/1000 := by unfold Kfunc;grind
      refine ⟨_,List.mem_append.mpr (.inr (.tail _ (.head _))),?_⟩
      rw [k] at r
      simp only [unitPrice,ite_true,rawAt];grind
    · have k : Kfunc X = 173/100-68/100*X := by unfold Kfunc;grind
      refine ⟨_,List.mem_append.mpr (.inr (.head _)),?_⟩
      rw [k] at r
      simp only [unitPrice,ite_true,rawAt];grind

theorem end_main (w : Bool) : Covers (mainRows w) true := by
  cases w
  · exact end_quadratic
  · exact end_broad

end OnlineRTSP.Deterministic
