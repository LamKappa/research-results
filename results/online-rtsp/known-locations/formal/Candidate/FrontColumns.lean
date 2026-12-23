import Candidate.PresentShape
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def markDen (i j : Index) (q : Rat) (b : Bool) (a : Row) :=
  1/(denominator i j a*(if b then 1 else capRate q))

def scheduleHead (i j : Index) (q : Rat) (b z : Bool) (a : Row) : Record16 :=
  let r := markDen i j q b a
  let g := shiftLine z
  let K (v : Rat) := (-1)*((1-a.slope)*v)
  ⟨r*K g.origin,r*K g.x,r*(1+a.intercept),r*(a.slope-1),r*((-1)+K g.V),r*K g.sigma,
    r*K g.y,fun k => r*ticketsLeft i j q a k + feeTime i q b k,
    r*K g.reserve,feeMass i q b⟩

theorem express_head (i j : Index) (q : Rat) (b z : Bool) (a : Row) :
    headLine i j q b z a=⟨scheduleHead i j q b z a,headCash i q b⟩ := by
  rw [headLine]
  rw [linear_explicit,bill_form,shifted_line]
  cases z <;> simp only [Fee.minus,Fee.plus,Fee.times,headBody,scheduleHead,markDen,
    shiftLine,ite_true,ite_false,Bool.false_eq_true,zeroP,zeroCash,zeroRow,
    Rat.add_zero,Rat.zero_add,Rat.mul_one,Rat.mul_zero] <;> rfl

theorem simple_prices {Q : A→Fee} {P : A→Record16} {s : Sheet} {v : Cash}
    (line : ∀ a,Q a=⟨P a,v⟩) (live : l≠[]) (chosen : Sealed l P s)
    (paid : money v u=true) : Rows (l.map Q) s u := by
  have k : Sealed l (fun i => (Q i).line) s := by
    have eq : (fun i => (Q i).line)=P := by funext a;rw [line]
    rw [eq];exact chosen
  exact priced (F:=Q) (v:=v) k live (fun i _ => congrArg Fee.price (line i)) paid

theorem front_prices {i j : Index} {q : Rat} {b z : Bool} {l : List Row} {s : Sheet}
    (live : l≠[]) (chosen : Sealed l (scheduleHead i j q b z) s)
    (paid : money (headCash i q b) u=true) :
    Rows (l.map (headLine i j q b z)) s u :=
  simple_prices (express_head i j q b z) live chosen paid

end OnlineRTSP.Deterministic.Columns

