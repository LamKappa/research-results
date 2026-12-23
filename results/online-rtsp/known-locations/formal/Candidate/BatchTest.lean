import Candidate.PriceTest

namespace OnlineRTSP.Deterministic

def members (sel : Index → Bool) := (List.finRange 4).filter sel

def lengthOn (sel : Index → Bool) :=
  feeSum (fun i => if sel i then feature (.remain i) else zeroFee)

def onLength (sel : Index → Bool) (z : Record16) :=
  total (fun i => if sel i then z.remain i else 0)

theorem length_eval (sel : Index → Bool) (z : Record16) (p : Cash) :
    (lengthOn sel).value z p = onLength sel z := by
  rw [lengthOn,fee_sum,onLength]
  apply congrArg total
  funext i;split
  · exact fee_feature z p (.remain i)
  · exact fee_zero z p

def keepTest (z : Record16) (p : Cash) (wide : Bool) (sel : Index → Bool) (q : Point) : Test :=
  ⟨mainRows wide,bulkCharge z p false q,dot q z.remain,onLength sel z,
    (members sel).map z.remain,.back⟩

def holdLine (sel : Index → Bool) (q : Point) (i : Index) (a : Row) : Fee :=
  let r := ((((feature .R).minus (feature .F)).minus (feature .V)).minus (feature .sigma))
  let b := r.plus ((lengthOn sel).times a.intercept)
  let t := b.plus (((feature .F).minus (bulkTime q)).times a.slope)
  (t.minus ((feature (.remain i)).times a.discount)).plus (bulkLoss false q)

def holdForms (wide : Bool) (sel : Index → Bool) (q : Point) :=
  (members sel).flatMap fun i => (mainRows wide).map (holdLine sel q i)

theorem missed_keep {z : Record16} {p : Cash} {wide : Bool} {sel : Index → Bool} {q : Point}
    (h : passes z (keepTest z p wide sel q) ≠ true) : FailLine z p (holdForms wide sel q) := by
  obtain ⟨s,ss,a,k,u⟩ := missed h
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp ss
  refine ⟨_,List.mem_flatMap.mpr ⟨i,m,List.mem_map.mpr ⟨a,k,rfl⟩⟩,?_⟩
  simp only [holdLine,fee_plus,fee_minus,fee_times,length_eval,bulk_time,bulk_loss,fee_feature,valAt]
  simp only [endQuote,keepTest,addTime,permit,Row.cost] at u
  grind

def mixTable (wide refined : Bool) := if refined then narrow else mainRows wide

theorem mix_prices (wide refined : Bool) : mixTable wide refined ∈ priceTables := by
  cases refined <;> cases wide <;> simp [mixTable,priceTables,mainRows]

def partPrice (i : Index) (q : Rat) (forest : Bool) : Fee :=
  if forest then graft i q else oldTrial i q

def outside (n : Nat) (i : Index) := decide (n ≤ i.val)
def inner (n : Nat) (i : Index) := decide (i.val < n)
def bigPrice (n : Nat) : Fee :=
  (feeSum (fun i => if outside n i then feature (.old i) else zeroFee)).times (3/2)

theorem big_range {z : Record16} {p : Cash}
    (l : ∀ i, 0 ≤ p.old i) (c : ∀ i, p.old i ≤ 2*z.remain i/3) (n : Nat) :
    0 ≤ (bigPrice n).value z p ∧ (bigPrice n).value z p ≤ onLength (outside n) z := by
  have each (i : Index) :
      let u := (if outside n i then feature (.old i) else zeroFee).value z p
      0 ≤ u ∧ 3/2*u ≤ (if outside n i then z.remain i else 0) := by
    have ll := l i;have cc := c i
    split
    · simp only [fee_feature,valAt];grind
    · rw [fee_zero];grind
  have a:=each 0;have b:=each 1;have d:=each 2;have e:=each 3
  rw [bigPrice,fee_times,fee_sum,onLength];unfold total;grind

def mixTest (z : Record16) (p : Cash) (wide refined : Bool) (n : Nat)
    (i : Index) (q : Rat) (forest : Bool) : Test :=
  let w := q*z.remain i
  let h := (partPrice i q forest).value z p
  let heads := fun j => z.remain j + if i=j then h-w else 0
  ⟨mixTable wide refined,(bigPrice n).value z p+h,onLength (outside n) z+w,
    onLength (inner n) z-w+h,(members (inner n)).map heads,.back⟩

def denominator (i j : Index) (a : Row) :=
  1+a.intercept-(if i=j then a.discount else 0)
theorem denom_pos {a : Row} (h : a.good) (i j : Index) : 0 < denominator i j a := by
  have k := good_den h
  unfold denominator;split <;> grind

def mixCore (n : Nat) (i : Index) (q : Rat) (j : Index) (a : Row) : Fee :=
  let w := (feature (.remain i)).times q
  let base := ((((feature .R).minus (feature .F)).minus (feature .V)).minus (feature .sigma))
  let part := base.plus (((lengthOn (inner n)).minus w).times a.intercept)
  let time := ((feature .F).minus ((lengthOn (outside n)).plus w)).times a.slope
  let first := (feature (.remain j)).minus (if i=j then w else zeroFee)
  (part.plus time).minus (first.times a.discount)

def mixLine (n : Nat) (i : Index) (q gamma : Rat) (forest : Bool) (j : Index) (a : Row) :=
  let d := denominator i j a
  let f := (mixCore n i q j a).plus ((lengthOn (outside n)).times (max 0 (1-gamma*d)))
  (f.times (1/d)).plus ((partPrice i q forest).plus ((bigPrice n).times gamma))

def mixForms (wide refined : Bool) (n : Nat) (i : Index) (q gamma : Rat) (forest : Bool) :=
  (members (inner n)).flatMap fun j =>
    (mixTable wide refined).map (mixLine n i q gamma forest j)

theorem missed_mix {z : Record16} {p : Cash} {wide refined : Bool} {n : Nat}
    {i : Index} {q : Rat} {forest : Bool} (gamma : Rat)
    (l : ∀ i, 0 ≤ p.old i) (c : ∀ i, p.old i ≤ 2*z.remain i/3)
    (fail : passes z (mixTest z p wide refined n i q forest) ≠ true) :
    FailLine z p (mixForms wide refined n i q gamma forest) := by
  obtain ⟨s,m,a,k,u⟩ := missed fail
  obtain ⟨j,b,rfl⟩ := List.mem_map.mp m
  refine ⟨_,List.mem_flatMap.mpr ⟨j,b,List.mem_map.mpr ⟨a,k,rfl⟩⟩,?_⟩
  have good := good_row (mix_prices wide refined) k
  have den := denom_pos good i j
  obtain ⟨v,w⟩ := big_range l c n
  have mx : 0 < (mixCore n i q j a).value z p +
      denominator i j a * (partPrice i q forest).value z p + (bigPrice n).value z p := by
    simp only [endQuote,mixTest,addTime,permit,Row.cost] at u
    simp only [mixCore,fee_plus,fee_minus,fee_times,fee_feature,valAt,length_eval,denominator]
    by_cases eq : i=j
    · simp only [eq,ite_true,fee_times,fee_feature,valAt] at u ⊢;grind
    · simp only [eq,ite_false,fee_zero] at u ⊢;grind
  have h := mixed_pressure gamma den v w mx
  simp only [mixLine,fee_plus,fee_times,length_eval]
  simp only [Rat.div_def] at h ⊢
  grind

end OnlineRTSP.Deterministic
