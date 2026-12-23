import Candidate.NothingInternal
import Candidate.RealSteps
import Candidate.Terminals
namespace OnlineRTSP.Geo
open Network Listing
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {pairs : V → List V} {done : List V} {charge : V → Rat} {J : Nat}
    {g0 : Enclose.Book}

theorem no_groups (h : Geometry d pool o se s t K)
    (full : ∀ x,x∈pool) (clock : Geo.Dated d r pool o C p)
    (near : Near d (backbone d pool se t o) o line) (empty : totalPrice d pool se t=0) :
    let out := lastSweep d pool se t o line r
    Drive.Runs d r o 0 out.2 o out.1 ∧ (Drive.done out.2).Perm pool ∧
    out.1≤213/100*C ∧ out.1≤219/100*C := by
  obtain ⟨n,b,l⟩ := low_sweep h full clock near
  have k := h.total_bound full clock.trip near
  have t := Rat.mul_le_mul_of_nonneg_left clock.length (show (0:Rat)≤1+6*tau by have := tau_pos;grind)
  rw [empty] at l k
  refine ⟨n,b,noGroup_case (s:=via d o o line) clock.nonneg ?_ ?_⟩
  · rw [show staticAllowance=1+6*tau by decide +kernel];grind
  · grind

theorem static_long (h : Geometry d pool o se s t K)
    (full : ∀ x,x∈pool) (clock : Geo.Dated d r pool o C p)
    (near : Near d (backbone d pool se t o) o line)
    (long : 3*totalPrice d pool se t≤via d o o line) :
    let out := lastSweep d pool se t o line r
    Drive.Runs d r o 0 out.2 o out.1 ∧ (Drive.done out.2).Perm pool ∧ out.1≤213/100*C := by
  obtain ⟨n,b,l⟩ := low_sweep h full clock near
  have k := h.total_bound full clock.trip near
  have t := Rat.mul_le_mul_of_nonneg_left clock.length (show (0:Rat)≤1+6*tau by have := tau_pos;grind)
  have nn := clock.nonneg
  rw [show tau=1/100000000000000000000 by decide +kernel] at k t
  exact ⟨n,b,by grind⟩

theorem fallback_works {n : Nat} {v : Data n} {r : Calendar n} {se : List (Ball (Site n))}
    {s t : Stage (Site n)} {route : List (Site n)}
    (h : Geometry (geometry v) (sites n) none se s t K)
    (zero : ZeroWork v) (near : Near (geometry v) (backbone (geometry v) (sites n) se t none) none route)
    (large : totalPrice (geometry v) (sites n) se t=0 ∨
      3*totalPrice (geometry v) (sites n) se t≤via (geometry v) none none route) :
    let script := Drive.issue (lastSweep (geometry v) (sites n) se t none route (reveal r)).2
    Good v r script ∧ makespan v script≤213/100*OPT v r := by
  have m : 3*totalPrice (geometry v) (sites n) se t≤via (geometry v) none none route := by
    rcases large with e|e
    · rw [e,Rat.mul_zero];exact Route.via_pos ..
    · exact e
  obtain ⟨run,done,pay⟩ := static_long h all_sites (dated_opt v r) near m
  have a := Drive.complete zero run done
  exact ⟨a.1,Rat.le_trans a.2 pay⟩

end OnlineRTSP.Geo

