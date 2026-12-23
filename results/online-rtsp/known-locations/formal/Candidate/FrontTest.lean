import Candidate.BatchTest
namespace OnlineRTSP.Deterministic

def geomLine :=
  let n := (((feature .V).minus ((feature .one).times (1+alpha))).minus
    ((feature .x).times alpha)).minus (feature .reserve)
  ((n.times (1/alpha)).minus (feature .reserve)).plus (feature .y)

def geo (z : Record16) :=
  (z.V-(1+alpha)*z.origin-alpha*z.x-z.reserve)/alpha-z.reserve+z.y

def usedDelay (z : Record16) (read : Rat) := max z.sigma (max (geo z) (read-z.F))

theorem geo_eval (z : Record16) (p : Cash) : geomLine.value z p = geo z := by
  simp only [geomLine,fee_minus,fee_plus,fee_times,fee_feature,valAt,geo,Rat.div_def]
  grind

theorem second_exact {Route : Type} (p : Launch) (v : Proposal Route) (d read : Rat) :
    usedDelay (atStatus p.B (current p v d)) read = secondWait p v d read := by
  rw [record_exact]
  unfold usedDelay geo secondWait
  simp only [limit,buffer,alpha]
  grind

def perTest (z : Record16) (p : Cash) (read : Rat) (table : List Row)
    (i j : Index) (q : Rat) (forest : Bool) : Test :=
  let w := q*z.remain i
  let h := (if forest then graft i q else liveTrial i q).value z p
  ⟨table,h,w,z.R-w+h,[z.remain j + if i=j then h-w else 0],.front (usedDelay z read)⟩

def linearHead (i j : Index) (q : Rat) (a : Row) : Fee :=
  let time := (feature (.remain i)).times q
  let first := (feature (.remain j)).minus (if i=j then time else zeroFee)
  let part := ((feature .R).times (1+a.intercept)).plus ((feature .F).times (a.slope-1))
  (((part.minus (feature .V)).minus (time.times (a.intercept+a.slope)))).minus
    (first.times a.discount)

def headLine (i j : Index) (q : Rat) (forest geometric : Bool) (a : Row) : Fee :=
  let pay := if forest then graft i q else feature (.live i)
  let k := if forest then 1 else capRate q
  let s := if geometric then geomLine else feature .sigma
  let charge := (linearHead i j q a).minus (s.times (1-a.slope))
  (charge.times (1/(denominator i j a*k))).plus pay

theorem raw_head {z : Record16} {p : Cash} {read q : Rat}
    {table : List Row} {i j : Index} {forest : Bool}
    (h : passes z (perTest z p read table i j q forest) ≠ true) :
    ∃ a ∈ table,
      0 < (linearHead i j q a).value z p-(1-a.slope)*usedDelay z read+
        denominator i j a*(if forest then graft i q else liveTrial i q).value z p := by
  obtain ⟨s,m,a,u,k⟩ := missed h
  have e := List.mem_singleton.mp m
  subst s
  refine ⟨a,u,?_⟩
  simp only [endQuote,permit,addTime,perTest,Row.cost] at k
  simp only [linearHead,denominator,fee_minus,fee_times,fee_plus,fee_feature,valAt]
  by_cases eq : i=j
  · simp only [eq,ite_true,fee_times,fee_feature,valAt] at k ⊢;grind
  · simp only [eq,ite_false,fee_zero] at k ⊢;grind

theorem miss_entry {z : Record16} {p : Cash} {read q : Rat}
    {table : List Row} {i j : Index} {forest : Bool} (geometric : Bool)
    (legal : table ∈ priceTables) (positive : 0 < q)
    (h : passes z (perTest z p read table i j q forest) ≠ true) :
    FailLine z p (table.map (headLine i j q forest geometric)) := by
  obtain ⟨a,m,x⟩ := raw_head h
  have g := good_row legal m
  have pb := denom_pos g i j
  have less : (if geometric then geomLine else feature .sigma).value z p ≤ usedDelay z read := by
    cases geometric <;> simp only [Bool.false_eq_true,ite_false,ite_true,geo_eval,fee_feature,valAt,usedDelay] <;> grind
  refine ⟨_,List.mem_map.mpr ⟨a,m,rfl⟩,?_⟩
  simp only [headLine,fee_plus,fee_times,fee_minus]
  let c := if forest then 1 else capRate q
  have pc : 0 < c := by
    unfold c;split
    · grind
    · exact cap_pos positive
  let pay := if forest then graft i q else feature (.live i)
  have e : (if forest then graft i q else liveTrial i q).value z p = c*pay.value z p := by
    unfold c pay
    split
    · grind
    · exact fee_times .. 
  rw [e] at x
  have u := entry_pressure pc pb g.2.1 less x
  unfold c pay at u
  simp only [Rat.div_def] at u ⊢
  grind

def stampedLine (i : Index) (q stamp : Rat) (group : Fee) (a : Row) :=
  let d := denominator i i a*capRate q
  let F := feature .F
  let s := feature .sigma
  let exposure := (group.minus F).minus s
  let margin := ((feature .x).minus (feature .y)).times (max 0 (stamp-(1-a.slope)/d)/2)
  let charge := (linearHead i i q a).minus (s.times (1-a.slope))
  (((charge.times (1/d)).plus (feature (.live i))).minus (exposure.times stamp)).plus margin

theorem miss_stamped {z : Record16} {p : Cash} {read q stamp : Rat}
    {table : List Row} {i : Index} {group : Fee}
    (legal : table ∈ priceTables) (positive : 0 < q) (pos : 0 ≤ stamp)
    (nn : z.y ≤ z.x) (exposed : group.value z p ≤ read)
    (up : group.value z p ≤ z.F+z.sigma+(z.x-z.y)/2)
    (h : passes z (perTest z p read table i i q false) ≠ true) :
    FailLine z p (table.map (stampedLine i q stamp group)) := by
  obtain ⟨a,m,x⟩ := raw_head h
  have g := good_row legal m
  have pb := denom_pos g i i
  have pc := cap_pos positive
  simp only [Bool.false_eq_true,ite_false,liveTrial,fee_times,fee_feature,valAt] at x
  have ds : z.sigma ≤ usedDelay z read := by unfold usedDelay;grind
  have ev : z.sigma+(group.value z p-z.F-z.sigma) ≤ usedDelay z read := by unfold usedDelay;grind
  have y := stamped_pressure pc pb g.2.1 pos (show 0 ≤ (z.x-z.y)/2 by grind) ds ev (by grind) x
  refine ⟨_,List.mem_map.mpr ⟨a,m,rfl⟩,?_⟩
  simp only [stampedLine,fee_plus,fee_minus,fee_times,fee_feature,valAt]
  simp only [Rat.div_def] at y ⊢
  grind

end OnlineRTSP.Deterministic
