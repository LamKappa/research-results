import Candidate.Numeric
namespace OnlineRTSP.Deterministic

def modeChoices : Modes → List (Nat × Gate)
  | .whole g => [(0,g)]
  | .slack a b => [(1,a),(2,b)]
  | .work a b c => [(3,a),(4,b),(2,c)]

theorem choice_used (m : Modes) (s A : Rat) : modeAt s A m ∈ modeChoices m := by
  cases m <;> simp only [modeAt,modeChoices,List.mem_cons,List.not_mem_nil,or_false] <;> grind

def areaFor (c : Cell) (tag : Nat) : Area :=
  ⟨c.wing,c.frame,aStrip tag,sStrip tag⟩

def pairs (w : Nat) (c : Cell) :=
  (modeChoices c.target.mode).flatMap fun v =>
    (gateRequests w c.target.wide v.2).map fun r => (areaFor c v.1,r)

theorem pairs_hit (w : Nat) (c : Cell) (s A : Rat) (one : Bool) :
    (c.area s A,activeRequest w c one s A) ∈ pairs w c :=
  List.mem_flatMap.mpr ⟨_,choice_used c.target.mode s A,List.mem_map.mpr
    ⟨_,request_member w c.target.wide _ one,rfl⟩⟩

def leafTest (w : Nat) (c : Cell) :=
  (pairs w c).all fun v => menuCheck v.1 (basis c.target) v.2

def bandTest (w : Index) (z : RootBand) :=
  (z.branch.boxes z.range (roots w)).all (leafTest w.val)

def entireD : Bool := universe4.all fun w => (bands w).all (bandTest w)

theorem all_to_selected (h : entireD = true) {m : Point} (a : Ordered m) {x : Rat}
    (l : 0 ≤ x) (b : x ≤ 45/100) {q : Cell × Point} (route : pickCell x m = some q)
    (s A : Rat) (one : Bool) :
    menuCheck (q.1.area s A) (basis q.1.target)
      (activeRequest (active m).val q.1 one s A) = true := by
  obtain ⟨z,p,hp,mem,inBox⟩ := pickCell_spec a x l b
  obtain rfl := Option.some.inj (hp.symm.trans route)
  have forW := List.all_eq_true.mp h _ (all4 (active m))
  have hz := List.all_eq_true.mp forW _ mem
  have hx := List.all_eq_true.mp hz _ inBox.1
  exact List.all_eq_true.mp hx _ (pairs_hit _ _ s A one)

/-- The only finite-number hypothesis at the §10 decision layer is now
    a single closed Boolean expression. This does not assert it is true. -/
theorem from_entire {Route : Type} {p : Launch} {v : Proposal Route} {d : Rat}
    {o : List Nat} {live : Point} {c : Halves} (numericProof : entireD = true)
    (small : p.x ≤ 45/100) (ord : Ordered p.masses)
    (launch : p.Legal) (legal : v.Legal) (paid : Payable p v d)
    {lambda : Point} (cell : pickCell p.x p.masses = some (p.cell,lambda)) (single : Bool)
    (info : Readable (PlanId p v (active p.masses).val single) o
      (atStatus p.B (current p v d)) (actualPrices v live) c) :
    ActionWitness (PlanId p v (active p.masses).val single) o
      (atStatus p.B (current p v d)) (actualPrices v live) c :=
  decision_of_numeric small ord launch legal paid cell single info
    (all_to_selected numericProof ord launch.1 small cell _ _ _)

end OnlineRTSP.Deterministic
