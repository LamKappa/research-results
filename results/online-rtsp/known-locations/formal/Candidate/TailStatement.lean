import Candidate.UnifiedTail
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}
variable {job : Listing.Station Y0} {g0 : Enclose.Book} {l : List (Listing.Station Y0)}
    {parts : Y0 → List Y0} {x0 home : Y0} {tr : Listing.Trip Y0}

variable {a0 : Test} {z : Record16} {N δ E C leak : Rat} {enhance : Bool}

structure Debits (z : Record16) (a : Test) (head : Bool) (N S B spend err : Rat) : Prop where
  pricing : Deterministic.Covers a.table head
  signs : a.table ∈ priceTables
  passed : passes z a=true
  accounts : ∃ s∈a.heads, ∃ x y : Rat, 0≤x ∧ 0≤y ∧
    N=a.N-x-y ∧ B=z.F-a.useTime+addTime a.entry-y ∧ s-x-y≤S ∧
    N+spend≤z.R-a.useTime+a.loss-x-y+err

theorem Debits.charged (v : Debits z a0 enhance N S b u E) (nn : 0≤S) (lo : S≤N) :
    N-b+ledger enhance N b S+u≤permit z a0.entry-addTime a0.entry+E := by
  obtain ⟨s,m,x,y,c,d,g,f,r,w⟩ := v.accounts
  obtain ⟨a,t,cap⟩ := ledger_covered v.pricing v.signs nn lo b
  have good := good_row v.signs t
  have p := pass_iff.mp v.passed s m a t
  unfold endQuote at p
  have a0' := charge_cut good a0.N (z.F-a0.useTime+addTime a0.entry) s x (s-x) c Rat.le_refl
  have a1 := first_cut good (a0.N-x) (z.F-a0.useTime+addTime a0.entry) (s-x) y S d r
  rw [g,f] at cap
  grind

omit [DecidableEq Y0] in
theorem receipt (m : Admissible pool parts l)
    (v : Debits z a0 enhance (sizeOfList l) (lead l) b
       (u+leak+risk (quota (sizeOfList l) b)) E) :
    sizeOfList l-b+priceBound enhance l b+risk (quota (sizeOfList l) b)+leak+u≤
      permit z a0.entry-addTime a0.entry+E := by
  have e := v.charged (basis_limited m).1 (basis_limited m).2
  unfold priceBound;grind

variable {Route : Type} {init : Launch} {plan : Proposal Route} {delay : Rat}

def status (p : Launch) (r : Proposal Route) (delay : Rat) :=
  atStatus p.B (Deterministic.current p r delay)

theorem permitted (p : Launch) (r : Proposal Route) (delay : Rat) (u : Entry) :
    permit (status p r delay) u-addTime u-rebateUsed p r u≤limit p r delay := by
  rw [status,record_exact];cases u <;> dsimp only [permit,addTime,rebateUsed] <;> grind

def rearAmount (r : Proposal Route) (earlier : Rat) : Entry → Rat
  | .front _ => earlier
  | .back => r.first

def leftBudget (p : Launch) (r : Proposal Route) (time earlier : Rat) : Entry → Rat
  | .front δ => 1+p.x+time+δ+earlier-(r.first+r.second)
  | .back => 1+p.x+time-r.second

theorem pay_window (nn : 0≤C) (entry : Entry)
    (start : leftBudget init plan delay u entry≤time+b) :
    C-(time+b)+8*Geo.tau*C≤Geo.backCost (rearAmount plan u entry) S+
      Extension (totalGap init.x C) delay init plan S entry := by
  have grow : C≤1+init.x+baseGap init.x C := by unfold baseGap;grind
  have overhead : 8*Geo.tau*C≤101*slackCost C := by
    have k := Rat.mul_le_mul_of_nonneg_right (show 8*Geo.tau≤101/100000000000 by decide +kernel) nn
    unfold slackCost;grind
  cases entry <;> simp only [leftBudget,rearAmount,Extension,Geo.backCost,totalGap,saving,
    Deterministic.extra] at start ⊢ <;> grind

theorem posted_cover (a : 0≤u) (m : time+b≤1+init.x+delay+δ+u) :
    max (time+b) C≤1+init.x+max (baseGap init.x C) (delay+δ)+u := by
  unfold baseGap;grind

end OnlineRTSP.HeadRule

