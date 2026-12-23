import Candidate.Address
import Candidate.Visits

namespace OnlineRTSP.Deterministic
def deck (r : Request) (w : Nat) :=
  Action.direct :: (unpackCombo 16 w).flatMap (fun a => (translate r a).actions)

def obligations (B : Rat) (r : Request) (o : List Nat) (w : Nat) :=
  (unpackCombo 16 w).map fun a =>
    feeTerm B (coef a:Rat) ((translate r a).forms o)

theorem obligation_sign (B : Rat) (r : Request) (o : List Nat) (w : Nat) :
    ∀ a ∈ obligations B r o w, 0 ≤ a.weight := by
  intro a m
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  exact Rat.natCast_nonneg

def stationPlan (r : Request) (o : List Nat) (z : Record16) (p : Cash) (c : Halves) :=
  (access r o).bind fun w => visit z p c (deck r w) o (timetable o)

theorem depot_rejected {r : Request} {o : List Nat} {w : Nat}
    {z : Record16} {p : Cash} {c : Halves}
    (noneHit : visit z p c (deck r w) o (timetable o) = none) :
    passes z (plainTest z) ≠ true :=
  visit_none noneHit (a:=.direct) (.head _) (.head _)

theorem no_actions {r : Request} {o : List Nat} {w : Nat}
    {z : Record16} {p : Cash} {c : Halves} (small : Slim r) (info : Readable r o z p c)
    (availableTags : ∀ x ∈ unpackCombo 16 w, allowedTag r o x = true)
    (noneHit : visit z p c (deck r w) o (timetable o) = none)
    {B : Rat} {s : Status} (pts : atStatus B s = z) :
    ∀ x ∈ obligations B r o w, x.fails s p := by
  intro x m
  obtain ⟨a,member,rfl⟩ := List.mem_map.mp m
  rw [fee_fails,pts]
  have use := translated small info.order (availableTags a member)
  apply ticket_failure use info
  intro t mt
  exact visit_none noneHit (.tail _ (List.mem_flatMap.mpr ⟨a,member,mt⟩)) (hit_station use mt)

def ActionWitness (r : Request) (o : List Nat) (z : Record16) (p : Cash) (c : Halves) :=
  ∃ w a prev future,
    access r o = some w ∧ stationPlan r o z p c = some a ∧
    a ∈ deck r w ∧ willPass z p c o a = true ∧
    timetable o = prev ++ a.stop::future ∧
    (∀ s ∈ prev, trialHere z p c (deck r w) o s = none) ∧
    trialHere z p c (deck r w) o a.stop = some a

variable {Route : Type} {p : Launch} {v : Proposal Route} {d : Rat}
def PlanId (p : Launch) (v : Proposal Route) (g : Nat) (one : Bool) :=
  activeRequest g p.cell one (spare p v) p.excess

def Area.certifies (g : Area) (B : Rat) (r : Request) (o : List Nat) (w : Nat) :=
  ∀ b, Weighted (obligations B r o w) b → ∃ Z, b.separates g Z

/-- (49) suffices for the actual first passing station. The auxiliary maximum
    for each label is now restricted to that label's concrete row list. -/
theorem dispatch_hits {g : Nat} {rho : Point} {scope : List Cell}
    (valid : ParamsOK g p.cell.span.hi p.cell.span.den p.cell.target = true)
    (sel : Certification g p.x p.masses scope (p.cell,rho))
    (launch : p.Legal) (legal : v.Legal) (paid : Payable p v d)
    {o : List Nat} {live : Point} {c : Halves} {r : Request}
    (small : Slim r) (mem : r ∈ allRequests)
    (info : Readable r o (atStatus p.B (current p v d)) (actualPrices v live) c)
    (test : ∀ w, access r o = some w →
        (p.cell.area (spare p v) p.excess).certifies p.B r o w) :
    ActionWitness r o (atStatus p.B (current p v d)) (actualPrices v live) c := by
  obtain ⟨w,m,t,_⟩ := access_valid mem info.order
  let z := atStatus p.B (current p v d)
  let pay := actualPrices v live
  cases h : visit z pay c (deck r w) o (timetable o) with
  | some a =>
    obtain ⟨ma,k,b,f,u,s,next⟩ := visit_some h
    refine ⟨w,a,b,f,m,?_,ma,k,u,s,next⟩
    rw [stationPlan,m]
    exact h
  | none =>
    have rej := reject_record p v d (depot_rejected h)
    have miss := no_actions small info (fun x k => (t x k).2.2) h (s:=current p v d)
      (B:=p.B) rfl
    obtain ⟨u,st,stop⟩ := dispatch_separates valid sel launch legal paid rej
      (v:=live) info.prices.2.1 info.observed (obligation_sign p.B r o w) (test w m)
    exact False.elim (stop (miss u st))

/-- Cell membership in the frozen route tree guarantees that the row
    lookup in the algorithm actually succeeds. -/
theorem routed_menu {m : Point} (ord : Ordered m) {x : Rat} (lo : 0 ≤ x) (hi : x ≤ 45/100)
    {q : Cell × Point} (hit : pickCell x m = some q) (single : Bool) (sigma A : Rat) :
    let w := (active m).val
    ParamsOK w q.1.span.hi q.1.span.den q.1.target = true ∧
    (∃ scope, Certification w x m scope q) ∧
    Slim (activeRequest w q.1 single sigma A) ∧
    activeRequest w q.1 single sigma A ∈ allRequests := by
  obtain ⟨z,q',h,mz,cert⟩ := pickCell_spec ord x lo hi
  obtain rfl := Option.some.inj (h.symm.trans hit)
  have hv : ∀ (zs : List RootBand) (j : Nat), seriesValid (active m).val j zs = true →
      z ∈ zs → z.branch.valid (active m).val z.range = true := by
    intro zs
    induction zs with
    | nil => simp
    | cons a l ih =>
      intro j h p
      rw [seriesValid,Bool.and_eq_true,Bool.and_eq_true] at h
      rcases List.mem_cons.mp p with rfl|p
      · exact h.1.2
      · exact ih _ h.2 p
  have ok := hv _ _ (early_valid (active m)).1 mz
  have gt := (modeAt_sound cert.2.2.1.2.2.2.2.2.2 sigma A).2
  have bound : (active m).val ≤ 3 := by have l : (active m).val < 4 := (active m).isLt;omega
  have u := chosenMenu_spec bound gt single
  exact ⟨Tree.cells_valid ok cert.1,⟨_,cert⟩,
    request_slim (w:=active m) (Nat.le_trans u.1 u.2),aggregate_contains mz
      (request_scope cert.1 single sigma A)⟩

end OnlineRTSP.Deterministic
