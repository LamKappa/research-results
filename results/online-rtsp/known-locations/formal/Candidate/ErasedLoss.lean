import Candidate.ErrorCarry
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}

def netTest (t : Test) (refund : Rat) (values : List Rat) : Test :=
  ⟨t.table,t.loss-refund,t.useTime,t.N-refund,values,t.entry⟩

theorem net_passes {values : List Rat} (seen : passes z entry=true) (ok : entry.table∈priceTables)
    (nn : 0≤a) (prior : ∀ v∈values,∃ u∈entry.heads,u-a≤v) :
    passes z (netTest entry a values)=true := by
  apply pass_iff.mpr
  intro x m b t
  obtain ⟨w,l,q⟩ := prior x m
  have c := pass_iff.mp seen w l b t
  have d := charge_cut (good_row ok t) entry.N (z.F-entry.useTime+addTime entry.entry) w a x nn q
  unfold endQuote at c
  simp only [netTest,endQuote]
  grind

structure GrossIssue (lots : V→Lot) (X : List V) (z : Record16) (test : Test) (head : Bool)
    (absent : Rat) : Prop where
  pricing : Deterministic.Covers test.table head
  valid : test.table∈priceTables
  test0 : passes z test=true
  funds : sumOn X (fun x => (lots x).before)=z.R
  total : z.R≤3/2
  clock : sumOn X (fun x => (lots x).bid)=test.useTime
  fee : sumOn X (fun x => (lots x).loss)+absent=test.loss
  scheduled : sumOn X (fun x => (lots x).initial)+absent=test.N
  refunded : 0≤absent

omit [DecidableEq V] in
theorem GrossIssue.finalize {names : List Rat} (v : GrossIssue lots X z entry head a)
    (prior : ∀ x∈names,∃ y∈entry.heads,y-a≤x) :
    Issued lots X z (netTest entry a names) head := by
  refine ⟨v.pricing,v.valid,net_passes v.test0 v.valid v.refunded prior,v.funds,v.total,v.clock,?_,?_⟩
  · have := v.fee;simp only [netTest];grind
  · have := v.scheduled;simp only [netTest];grind

def closedShift (t : Test) (a : Rat) := t.heads.map (fun x => max 0 (x-a))

omit [DecidableEq V] in
theorem GrossIssue.shift (v : GrossIssue lots X z entry head a) :
    Issued lots X z (netTest entry a (closedShift entry a)) head := by
  apply v.finalize
  intro x hx
  obtain ⟨y,k,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,k,by grind⟩

end OnlineRTSP.Advance

