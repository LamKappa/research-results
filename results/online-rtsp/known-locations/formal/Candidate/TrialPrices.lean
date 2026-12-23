import Candidate.Fees
import Candidate.ScalarGates

namespace OnlineRTSP.Deterministic

def signedRow (R F V t : Fee) (a : Row) : Fee :=
  (((R.times (1+a.intercept)).plus (F.times (a.slope-1))).minus V).minus t

def directLine (a : Row) :=
  signedRow (feature .R) (feature .F) (feature .V) (feature .sigma) a

def oldBound :=
  (((feature .F).plus (feature .sigma)).plus
    (((feature .x).minus (feature .y)).times (1/2))).minus (feeSum (fun i => feature (.old i)))

def heldBound := (feature .reserve).minus (feeSum (fun i => feature (.held i)))
def capLine (i : Index) :=
  ((feature (.remain i)).times (2/3)).minus (feature (.old i))
def capCurrent (i : Index) := (feature (.old i)).minus (feature (.live i))

def installed (z : Record16) (c : Cash) (i : Index) (q : Rat) :=
  q*(z.masses i/2+c.old i) + (1-q)*(3/2*z.masses i-z.remain i+c.reserve i)
def graft (i : Index) (q : Rat) : Fee :=
  let spare := ((feature (.mass i)).times (3/2-q)).plus ((feature (.remain i)).times (q-1))
  (spare.plus ((feature (.old i)).times q)).plus ((feature (.held i)).times (1-q))

theorem install_value (z : Record16) (c : Cash) (i : Index) (q : Rat) :
    (graft i q).value z c = installed z c i q := by
  simp only [graft,fee_plus,fee_times,fee_feature,valAt,installed]
  grind

def oldTrial (i : Index) (q : Rat) : Fee := (feature (.old i)).times (capRate q)
def liveTrial (i : Index) (q : Rat) : Fee := (feature (.live i)).times (capRate q)

def standard (z : Record16) (x : Rat) (a : Row) :=
  baseOffer a z.R z.F z.V z.sigma x

def normalized (a : Row) (w : Fee) : Fee :=
  let part := ((((feature .F).times (a.slope-1)).minus (feature .V)).minus
    (feature .sigma)).minus (w.times (a.intercept+a.slope))
  (feature .R).plus (part.times (1/(1+a.intercept)))

theorem normalized_value (z : Record16) (c : Cash) (a : Row) (w : Fee) :
    (normalized a w).value z c = standard z (w.value z c) a := by
  simp only [normalized,fee_plus,fee_times,fee_minus,fee_feature,valAt,standard,baseOffer,Rat.div_def]
  grind

def bulkTime (q : Point) := feeSum (fun i => (feature (.remain i)).times (q i))

def bulkLoss (forest : Bool) (q : Point) := feeSum (fun i =>
  if forest && decide (0 < q i ∧ q i < 1) then graft i (q i) else oldTrial i (q i))

def bulkCharge (z : Record16) (p : Cash) (forest : Bool) (q : Point) :=
  total (fun i => if forest && decide (0 < q i ∧ q i < 1)
    then installed z p i (q i) else capRate (q i)*p.old i)

theorem bulk_time (z : Record16) (p : Cash) (q : Point) :
    (bulkTime q).value z p = dot q z.remain := by
  simp only [bulkTime,fee_sum,fee_times,fee_feature,valAt,total,dot]

theorem bulk_loss (z : Record16) (p : Cash) (forest : Bool) (q : Point) :
    (bulkLoss forest q).value z p = bulkCharge z p forest q := by
  rw [bulkLoss,fee_sum,bulkCharge]
  apply congrArg total
  funext i
  split
  · exact install_value ..
  · simp only [oldTrial,fee_times,fee_feature,valAt]

def basicLine (w loss : Fee) (a : Row) := (normalized a w).plus loss

theorem basic_equiv {z : Record16} {p : Cash} {a : Row} (ha : a.plain) (w loss : Fee) :
    0 < z.R-z.F+loss.value z p+a.cost (z.R-w.value z p+loss.value z p)
        (z.F-w.value z p) 0-z.V-z.sigma ↔ 0 < (basicLine w loss a).value z p := by
  rw [basicLine,fee_plus,normalized_value,standard,base_identity ha]

theorem direct_equiv {z : Record16} {p : Cash} (a : Row) :
    (directLine a).value z p = z.R-z.F+a.cost z.R z.F 0-z.V-z.sigma := by
  simp only [directLine,signedRow,fee_plus,fee_minus,fee_times,fee_feature,valAt,Row.cost]
  grind

theorem price_bounds (z : Record16) (p : Cash) :
    oldBound.value z p = z.F+z.sigma+(z.x-z.y)/2-total p.old ∧
    heldBound.value z p = z.reserve-total p.reserve ∧
    (∀ i, (capLine i).value z p = 2*z.remain i/3-p.old i) ∧
    (∀ i, (capCurrent i).value z p=p.old i-p.live i) := by
  simp only [oldBound,heldBound,capLine,capCurrent,fee_plus,fee_minus,fee_times,
    fee_sum,fee_feature,valAt]
  grind

end OnlineRTSP.Deterministic
