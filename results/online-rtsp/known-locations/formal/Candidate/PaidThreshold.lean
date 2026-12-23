import Candidate.TailStatement
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}
variable {job : Listing.Station Y0} {g0 : Enclose.Book} {l : List (Listing.Station Y0)}
    {parts : Y0 → List Y0} {x0 home : Y0} {tr : Listing.Trip Y0}

variable {Route : Type} {init : Launch} {plan : Proposal Route}
    {delay C E u0 cut : Rat} {test : Test} {enhance : Bool}
    {se : List (Geo.Ball Y0)} {s t : Geo.Stage Y0} {J : Nat}
    {options : Geo.Alternates Y0} {clock : List (Y0×Rat)}

def lengthTerms (d : Space Y0) (o : Y0) (p : Launch) (z : Proposal Route)
    (w : Geo.Alternates Y0) :=
  via d o o w.1=p.length ∧ length d o w.2.2.1=z.first ∧ length d w.2.1 w.2.2.2=z.second

theorem shortcut_test (m : Geo.LocatedList d0 pool se t o parts l)
    (h : Geo.Geometry d0 pool o se s t (2*Geo.sparseFactor J)) (full : ∀ x,x∈pool)
    (shape : lengthTerms d0 o init plan options)
    (cover : Geo.FullOptions o (Geo.wanted pool o (luggage l tr.2.2)) options) :
    shortcutOK init plan (via d0 o o (Geo.lastPrice d0 pool o l tr J options)) := by
  have k := m.tight (tr:=tr) h full cover
  rw [Geo.lengthCap,shape.1,shape.2.1,shape.2.2] at k
  unfold shortcutOK;grind

theorem extension_enough (h : shortcutOK init plan S)
    (nn : 0≤C) (cost : delay ≤ baseGap init.x C+100*slackCost C)
    (stopped : ∀ t, test.entry=.front t →
      t≤totalGap init.x C-delay+init.x+Deterministic.extra init plan-S) :
    0≤Extension (totalGap init.x C) delay init plan S test.entry := by
  exact nonnegative_extension h (by unfold totalGap;unfold slackCost at *;grind) _ stopped

theorem combine_pass {T r loss E : Rat} (nn : 0≤C) (charge : 1+init.x≤staticAllowance*C)
    (ds : D≤C/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (clock : delay ≤ baseGap init.x C+100*slackCost C) (ok : shortcutOK init plan S)
    (entry : Entry) (wait : 0≤addTime entry) (ex : 0≤E)
    (upper : r≤1+init.x+delay+addTime entry+E)
    (endTime : T≤max r C+S+(loss+Extension (totalGap init.x C) delay init plan S entry))
    (spend : loss+E≤permit (status init plan delay) entry-addTime entry+smallError C D) :
    T≤219/100*C := by
  have top : max r C≤1+init.x+max (baseGap init.x C) (delay+addTime entry)+E := by
    unfold baseGap;grind
  apply short_case (E:=loss+E+Extension (totalGap init.x C) delay init plan S entry)
    (R:=0) nn charge ds clock ok entry wait _ _ (permitted init plan delay entry)
  · grind
  · grind

theorem through_pass (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (m : Geo.LocatedList d0 pool se t o parts l)
    (h : Geo.Geometry d0 pool o se s t (2*Geo.sparseFactor J)) (full : ∀ x,x∈pool)
    (timed : Geo.Dated d0 π pool o C clock)
    (leg : d0.d o x0 ≤rearAmount plan cut test.entry) (nn : 0≤time)
    (charge : 1+init.x≤staticAllowance*C) (ds : D≤C/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (first : delay≤baseGap init.x C+100*slackCost C)
    (shape : lengthTerms d0 o init plan options)
    (wait : 0≤addTime test.entry) (ex : 0≤E)
    (arrival : leftBudget init plan delay cut test.entry≤time+b)
    (upper : time+driveLength d0 x0 o l+b≤1+init.x+delay+addTime test.entry+E)
    (cost : Debits (status init plan delay) test enhance (sizeOfList l) (lead l) b
      (E+leakage d0 parts l+risk (quota (sizeOfList l) b)) (smallError C D))
    (cover : Geo.FullOptions o (Geo.wanted pool o (luggage l
      (process g0 d0 pool π o l x0 time b enhance).2.2)) options)
    (stopped : ∀ t, test.entry=.front t →
      t≤totalGap init.x C-delay+init.x+Deterministic.extra init plan-
        via d0 o o (Geo.lastPrice d0 pool o l (process g0 d0 pool π o l x0 time b enhance) J options)) :
    Geo.FinalCost d0 o x0 π l time
      (completeRun g0 d0 pool π o l x0 time b enhance J options) (219/100*C) := by
  have ok := shortcut_test m h full shape cover
  have v := extension_enough ok timed.nonneg first stopped
  have u := pay_window (S:=via d0 o o (Geo.lastPrice d0 pool o l
    (process g0 d0 pool π o l x0 time b enhance) J options)) timed.nonneg test.entry arrival
  have z := faithful f strict m h full timed leg nn enhance b options v u
  refine ⟨z.closes,z.serves,?_⟩
  have p := z.paid
  unfold footprint at p
  apply combine_pass (loss:=sizeOfList l-b+priceBound enhance l b+risk (quota (sizeOfList l) b)+leakage d0 parts l)
    timed.nonneg charge ds first ok test.entry wait ex upper _ (receipt m.ok cost)
  grind

end OnlineRTSP.HeadRule

