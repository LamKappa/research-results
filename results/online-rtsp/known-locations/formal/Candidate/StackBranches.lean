import Candidate.StaticPages
import Candidate.FinalRates
import Candidate.ChildInputs
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
theorem join_one {l : List A} {f : A→List Fee} {a : A} {s : Sheet}
    (e : l=[a]) (h : Rows (f a) s v) :
    Printed (l.flatMap f) [s] v := by
  rw [e,List.flatMap_cons,List.flatMap_nil,List.append_nil];exact h.stack

theorem join_two {l : List A} {f : A→List Fee} {a b : A} {s t : Sheet}
    (e : l=[a,b]) (h : Rows (f a) s v) (j : Rows (f b) t v) :
    Printed (l.flatMap f) [s,t] v := by
  rw [e,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact h.stack.tandem j.stack

theorem join_three {l : List A} {f : A→List Fee} {a b c : A} {s t r : Sheet}
    (e : l=[a,b,c]) (h : Rows (f a) s v) (j : Rows (f b) t v) (k : Rows (f c) r v) :
    Printed (l.flatMap f) [s,t,r] v := by
  rw [e,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact h.stack.tandem (j.stack.tandem k.stack)

def primary (a : Row) : Record16 := ⟨0,0,1+a.intercept,a.slope-1,-1,-1,0,zeroP,0,zeroP⟩
theorem primary_exact (a : Row) : directLine a=⟨primary a,zeroCash⟩ := by
  simp only [directLine,signedRow,Fee.plus,Fee.times,Fee.minus,zeroP,zeroCash,zeroRow,
    feature,primary,Rat.mul_zero,Rat.mul_one,Rat.add_zero,Rat.zero_add]
  rfl

theorem typed {l : List Row} {m : Row→Fee} {g : Row→Record16} {w : Cash}
    {s : Sheet} (eq : ∀ a,m a=⟨g a,w⟩) (a : l.isEmpty=false)
    (ok : l.all (fun x => covered (g x))=true) (exact0 : rolls l g=s)
    (c : money w u=true) :
    Rows (l.map m) s u := by
  apply simple_prices eq (List.isEmpty_eq_false_iff.mp a) _ c
  exact bindRows ok exact0

end OnlineRTSP.Deterministic.Columns
