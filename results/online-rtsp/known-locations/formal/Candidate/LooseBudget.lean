import Candidate.Deferral
namespace OnlineRTSP.Deterministic

structure Row where
  intercept : Rat
  slope : Rat
  discount : Rat

def Row.cost (a : Row) (N b S : Rat) := a.intercept*N+a.slope*b-a.discount*S

def Row.good (a : Row) :=
  0 ≤ a.slope ∧ a.slope ≤ 1 ∧ 0 ≤ a.discount ∧
  a.discount ≤ a.intercept+a.slope ∧ 3/4 < 1+a.intercept-a.discount

def Row.plain (a : Row) := a.good ∧ a.discount = 0 ∧ a.intercept ≤ 2263/10000000

variable {Route : Type} {p : Launch} {z : Proposal Route} {d : Rat}

/-- Failure of the actual first (no extra work) test is sufficient to
    bound the domain used to pay the errors in (49). -/
def Rejected (p : Launch) (z : Proposal Route) (d : Rat) :=
  ∃ a : Row, a.plain ∧ limit p z d + spare p z <
    p.work - free p z d + a.cost p.work (free p z d) 0

theorem rejection_bound (h : p.Legal) (reject : Rejected p z d) :
    0 < 150034/100000-1-alpha*(1+p.x)-alpha*d-buffer p z d-spare p z-
          min p.excess (p.B+buffer p z d) := by
  obtain ⟨_,_,_,_,e,l,r,_⟩ := h
  obtain ⟨a,⟨⟨b,c,_⟩,_,i⟩,u⟩ := reject
  have bmax := Rat.mul_le_mul_of_nonneg_right i r
  unfold Launch.L at l
  have res : a.intercept*p.work ≤ 34/100000 := by grind
  unfold limit Row.cost at u
  by_cases pos : 0 ≤ free p z d
  · have w := Rat.mul_le_mul_of_nonneg_right c pos
    unfold free at pos w u
    grind
  · have w := Rat.mul_le_mul_of_nonneg_left (show free p z d ≤ 0 by grind) b
    unfold free at pos w u
    grind

theorem rejection_small (h : p.Legal) (pr : z.Legal) (pay : Payable p z d)
    (b : 34/100 ≤ p.B) (reject : Rejected p z d) :
    0 < free p z d ∧ d < 2 ∧ buffer p z d < 4/10 ∧
    p.excess < 4/10 ∧ spare p z < 4/10 := by
  have r := rejection_bound h reject
  have pos := pay.1
  have k := Rat.le_trans (sum_nn pr.1) pay.2.1
  have s := spare_nonneg p z
  have px := h.1
  have ex := h.2.2.2.2.1
  unfold alpha at r
  unfold free
  grind

def current (p : Launch) (z : Proposal Route) (d : Rat) :=
  control p.x p.y (spare p z) p.L p.excess (buffer p z d) d p.dec p.masses

def actualPrices (z : Proposal Route) (live : Point) : Cash := ⟨z.old,live,z.reserve⟩

theorem payment_nine (h : p.Legal) (pr : z.Legal) (pay : Payable p z d)
    (b : 34/100 ≤ p.B) (reject : Rejected p z d)
    {v : Point} (nn : ∀ i, 0 ≤ v i) (cap : ∀ i, v i ≤ z.old i) :
    (actualPrices z v).each (0 ≤ ·) ∧
      (current p z d).rent + (actualPrices z v).amount ≤ 9 := by
  obtain ⟨_,dd,rr,_,ss⟩ := rejection_small h pr pay b reject
  obtain ⟨_,_,_,_,_,_,nr,_⟩ := h
  obtain ⟨rs,old,le⟩ := pr
  have rz := pay.2.1
  have vv : total v ≤ total z.old := by
    have u0:=cap 0;have u1:=cap 1;have u2:=cap 2;have u3:=cap 3
    unfold total;grind
  refine ⟨⟨old,nn,rs⟩,?_⟩
  have sum : total (current p z d).levels = p.L+buffer p z d+d := by
    simp only [current,control,total,qa,qb,qc,qd]
    grind
  simp only [Status.rent,sum,Cash.amount,actualPrices]
  change p.L+buffer p z d+d+spare p z+(total z.old+total v+total z.reserve) ≤ 9
  unfold Launch.L;grind

theorem dispatch_separates {w : Nat} {rho : Point} {scope : List Cell}
    (valid : ParamsOK w p.cell.span.hi p.cell.span.den p.cell.target = true)
    (sel : Certification w p.x p.masses scope (p.cell,rho))
    (h : p.Legal) (pr : z.Legal) (pay : Payable p z d) (reject : Rejected p z d)
    {v : Point} (nn : ∀ i, 0 ≤ v i) (cap : ∀ i, v i ≤ z.old i)
    {xs : List Term} (pos : ∀ x ∈ xs, 0 ≤ x.weight)
    (test : ∀ b, Weighted xs b → ∃ Z, b.separates (p.cell.area (spare p z) p.excess) Z) :
    ∃ x ∈ xs, ¬ x.fails (current p z d) (actualPrices z v) := by
  have b : 34/100 ≤ p.B := sel.2.2.1.2.2.1
  obtain ⟨pn,nine⟩ := payment_nine h pr pay b reject nn cap
  obtain ⟨ok,af⟩ := Cell.fit valid sel (applied p z h pr pay)
  exact not_all_fail ok af pn nine pos test

end OnlineRTSP.Deterministic
