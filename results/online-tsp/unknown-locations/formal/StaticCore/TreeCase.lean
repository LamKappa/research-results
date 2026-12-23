import StaticCore.TreeTime
namespace OnlineRTSP.Stack
variable {I : Type} {n : I → Nat} {x y z : I → Expr}

def Restricted (n : I → Nat) (x y : I → Expr) (P : I → Prop) : Prop :=
  PT (fun i : Subtype P => n i.val) (fun i => x i.val) (fun i => y i.val)

theorem PT.restrict (h : PT n x y) (P : I → Prop) : Restricted n x y P :=
  h.reindex Subtype.val

theorem PT.choose (h : PT n x z)
    (nil : Restricted n x y (fun i => z i=.tip))
    (pair : Restricted n x y (fun i => z i≠.tip)) : PT n x y := by
  obtain ⟨test,p,h⟩ := h
  obtain ⟨no,q,g⟩ := nil
  obtain ⟨yes,t,f⟩ := pair
  refine ⟨onTop test no yes,22*p+q+t+21,fun i => ?_⟩
  obtain ⟨c,s,bd⟩ := h i
  have := ticks_le .both (x i)
  have := ticks_le .main (x i)
  cases e : z i with
  | tip =>
    obtain ⟨d,a,b⟩ := g ⟨i,e⟩
    dsimp only at a b
    rw [e] at s
    refine ⟨_,s.falseCase a yes,?_⟩
    change _ ≤ 22*p.atN (n i)+q.atN (n i)+t.atN (n i)+21
    omega
  | node l r =>
    obtain ⟨d,a,b⟩ := f ⟨i,by rw [e];intro q;cases q⟩
    dsimp only at a b
    rw [e] at s bd
    rw [weight_node] at bd
    have := ticks_le .drop l;have := ticks_le .drop r
    refine ⟨_,s.trueCase a no,?_⟩
    change _ ≤ 22*p.atN (n i)+q.atN (n i)+t.atN (n i)+21
    omega

def bit (d : Bool) := if d then Expr.node .tip .tip else Expr.tip
theorem bit_zero : bit false=.tip := rfl
theorem bit_one : bit true=.node .tip .tip := rfl
theorem weight_bit (b : Bool) : weight (bit b) ≤ 3 := by cases b <;> decide

theorem PT.ite {b : I → Bool} (h : PT n x (fun i => bit (b i)))
    (nil : Restricted n x y (fun i => b i=false))
    (pair : Restricted n x y (fun i => b i=true)) : PT n x y := by
  have e : (fun i => bit (b i)=.tip)=(fun i => b i=false) := by
    funext i;apply propext;cases b i <;> decide
  have f : (fun i => bit (b i)≠.tip)=(fun i => b i=true) := by
    funext i;apply propext;cases b i <;> decide
  exact h.choose (by rw [e];exact nil) (by rw [f];exact pair)

theorem PT.iteBoth {b : I → Bool} (h : PT n x (fun i => bit (b i)))
    (yes : PT n x y) (no : PT n x z) :
    PT n x (fun i => if b i then y i else z i) := by
  apply h.ite
  · exact (no.reindex Subtype.val).same (fun i => by simp [i.property])
  · exact (yes.reindex Subtype.val).same (fun i => by simp [i.property])

end OnlineRTSP.Stack
