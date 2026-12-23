import Candidate.Interpolation

namespace OnlineRTSP.Pricing

def contains (v : Region) (x : Rat) :=
  decide (unitX v.lo ≤ x ∧ x ≤ unitX (upper v))

def choose (x : Rat) := tables.find? fun v => contains v x

theorem chosen {x : Rat} (a : 0 ≤ x) (b : x ≤ 3) :
    ∃ v, choose x = some v ∧ v ∈ tables ∧ verified v = true ∧ InBox v x := by
  unfold choose
  cases e : tables.find? _ with
  | none =>
    obtain ⟨u,m,h⟩ := table_contains x a b
    exact False.elim (List.find?_eq_none.mp e u m (decide_eq_true h))
  | some v =>
    have m := List.mem_of_find?_eq_some e
    have k := List.find?_some e
    exact ⟨v,rfl,m,chain_verified all_tables _ m,by simpa [InBox,contains] using k⟩

def weight (v : Region) (x : Rat) : Rat :=
  (x-unitX v.lo)/(unitX (upper v)-unitX v.lo)

theorem weight_spec {v : Region} {x : Rat} (h : verified v = true) (hx : InBox v x) :
    0 ≤ weight v x ∧ weight v x ≤ 1 ∧ x=blend (unitX v.lo) (unitX (upper v)) (weight v x) := by
  have lt := (valid_region h).2.2.1
  have pos : 0 < unitX (upper v)-unitX v.lo := by
    have p := Rat.natCast_lt_natCast.mpr lt
    unfold unitX;grind
  obtain ⟨a,b⟩ := hx
  have same : weight v x * (unitX (upper v)-unitX v.lo) = x-unitX v.lo :=
    Rat.div_mul_cancel (Rat.ne_of_gt pos)
  refine ⟨?_,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ pos
    rw [same];grind
  · apply Rat.le_of_mul_le_mul_right _ pos
    rw [same];grind
  · unfold blend;grind

theorem selected_budget {x : Rat} (a : 0 ≤ x) (b : x ≤ 3) :
    ∃ v, choose x = some v ∧ InBox v x ∧ (0 < v.n ∧ 0 < period v.rho x) ∧
     (cells v.left.prices).length=v.n ∧ (cells (rightSide v).prices).length=v.n ∧
     base v.rho x ≤ V v (weight v x) ∧ H v (weight v x) ≤ cap v.rho x := by
  obtain ⟨v,who,_,ok,hv⟩ := chosen a b
  obtain ⟨n,m,_,_,p,q⟩ := valid_region ok
  have c := Rat.natCast_pos.mpr m
  obtain ⟨l,h,eq⟩ := weight_spec ok hv
  have result := verified_interpolates ok l h
  rw [←eq] at result
  exact ⟨v,who,hv,⟨n,by unfold period;grind⟩,(ends n p).1,(ends n q).1,result⟩

def ceilingCost (v : Region) (x C : Rat) :=
  let P := period v.rho x
  let t := weight v x
  let extra := max (1+x) C - (1+x)
  2*(1+x)+1/2 - V v t/P + (1+H v t/P)*extra +
     C/1000000000 + 2*C/10000000

theorem scaled_bill {x C v s B : Rat} (hC : 0 ≤ C)
    (res : 1 + x ≤ (1 + 6/100000000000000000000)*C) (hp : 0 < B)
    (cash : B*(1/2-alpha*(1+x)) ≤ v)
    (peakBound : s ≤ (1+alpha)*B) :
    2*(1+x)+1/2-v/B + (1+s/B)*(max (1+x) C-(1+x)) +
      C/1000000000 + 2*C/10000000 ≤ (213/100)*C := by
  have q : 1/2-alpha*(1+x) ≤ v/B := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.mul_comm]
    exact cash
  have w : s/B ≤ 1+alpha := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact peakBound
  have u := Rat.mul_le_mul_of_nonneg_right w
     (show 0 ≤ max (1+x) C - (1+x) from by grind)
  unfold alpha at *
  grind

/-- Uniform consequence of (40) once its hypothesis has been justified
    from the actual service procedure. This theorem concerns the numerical
    price envelope with all endpoint columns. -/
theorem selected_ceiling {x C : Rat} {v : Region} (a : 0 ≤ x) (b : x ≤ 3)
    (h : choose x = some v) (hC : 0 ≤ C)
    (res : 1+x ≤ (1+6/100000000000000000000)*C) :
    ceilingCost v x C ≤ 213/100*C := by
  obtain ⟨u,key,_,⟨_,p⟩,_,_,v1,v2⟩ := selected_budget a b
  obtain rfl := Option.some.inj (h.symm.trans key)
  exact scaled_bill hC res p v1 v2

end OnlineRTSP.Pricing
