import Candidate.Deferral

namespace OnlineRTSP.Deterministic

variable {Route : Type} {p : Launch} {z : Proposal Route}

def Comparison (p : Launch) (z : Proposal Route) (delta eta e : Rat) :=
  extra p z ≤ e+eta ∧ total z.old ≤ p.B+p.x+delta-p.excess-z.second+eta ∧
  total z.reserve ≤ delta-e+eta

def FirstTour (p : Launch) (delta eta e : Rat) :=
  p.excess+p.c-delta+(1-p.a)*e-p.k*p.excess-3*eta ≤ p.L

/-- Offline projected paths only witness an upper bound on one entry.
    The minimizer is selected by the publicly computed maximum. -/
theorem prices_pay {delta eta e : Rat}
    (h : p.Legal) (eps : 0 ≤ eta) (gap : 0 ≤ delta)
    (a : 0 ≤ p.a) (b : p.a ≤ 1/5) (shortcut : p.length ≤ p.x-p.y)
    (first : FirstTour p delta eta e) (cmp : Comparison p z delta eta e) :
    Payable p z (delta+100*eta) := by
  have le := h.2.2.2.2.2.1
  obtain ⟨x,m,r⟩ := cmp
  have w : tail p z ≤ z.second + (p.x-p.y)/2 := by unfold tail;grind
  have rate := Rat.mul_le_mul_of_nonneg_left x (show 0 ≤ 1-p.a by grind)
  have an := Rat.mul_nonneg a eps
  unfold FirstTour at first
  rw [deferral_iff p z le]
  unfold defer spare
  grind

theorem launch_delay (z : Proposal Route) (l : List (Proposal Route))
    {delta eta e : Rat} (h : p.Legal) (eps : 0 ≤ eta) (gap : 0 ≤ delta)
    (a : 0 ≤ p.a) (b : p.a ≤ 1/5) (shortcut : p.length ≤ p.x-p.y)
    (first : FirstTour p delta eta e)
    (cmp : ∃ y ∈ z::l, Comparison p y delta eta e) :
    let v := winner p z l
    v ∈ z::l ∧ Payable p v (defer p v) ∧ 0 ≤ defer p v ∧ defer p v ≤ delta+100*eta := by
  obtain ⟨y,m,q⟩ := cmp
  obtain ⟨r,u,x⟩ := comparison_chronology p z h.2.2.2.2.2.1 l m
    (prices_pay h eps gap a b shortcut first q)
  exact ⟨r,u,u.1,x⟩

def saving (z : Proposal Route) (finish : Rat) := max (finish/2) (finish-z.first)
def shortcutOK (p : Launch) (z : Proposal Route) (finish : Rat) :=
  finish ≤ p.length ∧ finish ≤ z.first+z.second ∧ finish ≤ 2*z.second

theorem rebate {s : Rat} (h : shortcutOK p z s) :
    saving z s ≤ z.second ∧ z.second-saving z s+s ≤ tail p z ∧
    tail p z - (z.second-saving z s+s) ≤ z.second-saving z s := by
  obtain ⟨a,b,c⟩ := h
  unfold saving tail
  grind

/-- No hindsight term occurs in the implemented second deferral. -/
def secondWait (p : Launch) (z : Proposal Route) (d read : Rat) :=
  max (spare p z) (max (extra p z+p.y) (read-free p z d))

theorem second_bound {s d D read : Rat} (h : shortcutOK p z s) (s1 : p.length ≤ p.x-p.y)
    (slack : d ≤ D) (ears : 0 < read → read ≤ free p z d + (D-d)+p.x+extra p z-s)
    (funds : 0 < free p z d) :
    0 ≤ secondWait p z d read ∧ secondWait p z d read ≤ D-d+p.x+extra p z-s := by
  have ⟨a,b,_⟩ := rebate h
  have ns := spare_nonneg p z
  have sl := h.1
  have l := h.2.1
  have v : s ≤ p.x+extra p z := by unfold extra;grind
  unfold secondWait
  unfold spare at ns ⊢
  grind

/-- The two actual entrances have different recovery credits. -/
inductive Entry where
  | front (extraTime : Rat)
  | back

def Extension (D d : Rat) (p : Launch) (z : Proposal Route) (s : Rat) : Entry → Rat
  | .front t => D-d-t+p.x+extra p z-s
  | .back => D-d+z.second-saving z s

def addTime : Entry → Rat
  | .front t => t
  | .back => 0

def rebateUsed (p : Launch) (z : Proposal Route) : Entry → Rat
  | .front _ => 0
  | .back => spare p z

theorem nonnegative_extension {s d D : Rat} (h : shortcutOK p z s)
    (slack : d ≤ D) (entry : Entry) (stopped :
      ∀ t, entry = .front t → t ≤ D-d+p.x+extra p z-s) :
    0 ≤ Extension D d p z s entry := by
  cases entry with
  | front t => have h := stopped t rfl;rw [Extension];grind
  | back => have j := (rebate h).1;rw [Extension];grind

/-- Combines (33), (35) and (38) with no second use of the back credit. -/
theorem pay_returns {s d D delta E R A raw err : Rat} (h : shortcutOK p z s)
    (entry : Entry) (wait : 0 ≤ addTime entry) (slack : d ≤ D) (gap : delta ≤ D)
    (endTime : A ≤ 1+p.x + max delta (d+addTime entry) + E+s+R)
    (bill : E+R ≤ raw-addTime entry + Extension D d p z s entry + err) :
    A ≤ 1+p.x+2*D+p.x-buffer p z d+raw-addTime entry-rebateUsed p z entry+err := by
  have b := (rebate h).2.1
  cases entry with
  | front t =>
    simp only [addTime,Extension,rebateUsed,buffer] at *
    grind
  | back =>
    simp only [addTime,Extension,rebateUsed,buffer,spare] at *
    grind

end OnlineRTSP.Deterministic
