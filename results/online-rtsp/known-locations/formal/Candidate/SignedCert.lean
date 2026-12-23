import Candidate.DifferenceMatrix
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

def slim (s t : Sheet) (u : Nat) := signed_check (s.size*t.size) (marginInt s t u)
def slim_test (s t : Sheet) (u : Nat) :=
  payable s.size u &&
    (if t.size<s.size then slim s t (u*rep t.size s.size)
     else decide (s.size<t.size) && slim t s (repeatDigit 1 t.size*expand s.size t.size u))

theorem margin_equal (lt : w.length<l.length) (a : ∀ i∈w,covered (G i)=true)
    (F : A→Record16) (u : Nat) :
    marginInt (rolls l F) (rolls w G) u =
    ((rolls l F).second (rolls w G) u:Int)-((rolls l F).first (rolls w G):Int) := by
  have d : ∀ j∈w,norm (G j)<radix := fun _ m => sum_size (a _ m)
  dsimp only [rolls,marginInt,highReserve,Sheet.first,Sheet.second,Sheet.balance]
  rw [adjusted_rect lt a (List.Subset.refl _) F,add_columns,add_columns,expand_correct lt d,
    sparse_cross lt a (List.Subset.refl _),show features.length=16 from rfl]
  simp only [Int.natCast_add,Int.natCast_mul,show ((16:Nat):Int)=16 from rfl]
  omega

theorem slim_equal (lt : w.length<l.length) (a : ∀ i∈w,covered (G i)=true) (F : A→Record16) :
    slim (rolls l F) (rolls w G) u=(rolls l F).cert (rolls w G) u := by
  rw [slim,margin_equal lt a,difference_check];rfl

theorem quick_ok (a : Sealed l F s) (b : Sealed w G t) (ok : slim_test s t u=true) :
    s.tests t u=true := by
  rw [←a.precise,←b.precise] at ok ⊢
  rw [slim_test] at ok;rw [Sheet.tests]
  by_cases less : w.length<l.length
  · have h : (rolls w G).size<(rolls l F).size := less
    rw [ite_eq_left h,slim_equal less b.ready] at ok
    rw [ite_eq_left h];exact ok
  · have h : ¬(rolls w G).size<(rolls l F).size := less
    rw [ite_eq_right h,Bool.and_eq_true,Bool.and_eq_true] at ok
    have r : l.length<w.length := of_decide_eq_true ok.2.1
    rw [ite_eq_right h,Bool.and_eq_true,Bool.and_eq_true,←slim_equal r a.ready];exact ok

end OnlineRTSP.Deterministic.Columns

