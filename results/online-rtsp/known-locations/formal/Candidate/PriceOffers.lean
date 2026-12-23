import Candidate.TariffGrid
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}
variable {o j : V} {K : Rat} {spec : Accuracy}

variable {req : V → Bool} {a0 : V → Tariff} {fee1 fee2 : V → Rat}


def prices (d : Space V) (X : List V) (req : V → Bool) (a : V → Tariff) : Rules V :=
  ⟨d,coin X.length,req,fun v => (a v).options X.length⟩

theorem prices_limited (bounds : ∀ x ∈ X, ∀ y ∈ X, d.d x y ≤ 9/40)
    (req : V → Bool) (trust : ∀ x ∈ X, (a0 x).Trusted) :
    Limited (prices d X req a0) X (maxUnit X.length) := by
  refine ⟨arc_limit bounds rfl rfl,?_⟩
  intro u w p
  have v := (trust _ w).encoded p
  exact ⟨v.2.1,v.2.2.1⟩

def localLaw (a0 : V → Tariff) (w : Series V) (fee1 fee2 : V → Rat) (X : List V) :=
  ∀ x ∈ X, Tariff.PriceOK (a0 x) ((true,x) ∈ placements w) (fee1 x) (fee2 x)

theorem encode_comparison (d : Space V) (req : V → Bool) (X : List V)
    (trust : ∀ x ∈ Y, (a0 x).Trusted) (ok : localLaw a0 w fee1 fee2 Y) :
    ∃ r, Grants (prices d X req a0) Y w r ∧
      (expense r:Rat)*coin X.length ≤ sumOn Y fee1+Y.length*coin X.length ∧
      (reserve r:Rat)*coin X.length ≤ sumOn Y fee2+Y.length*coin X.length := by
  induction Y with
  | nil =>
    refine ⟨[],⟨.nil,by simp,by simp⟩,?_⟩
    simp [expense,reserve,totalBits,sumOn,Rat.zero_mul,Rat.zero_add]
  | cons x Y ih =>
    obtain ⟨r,g,e,f⟩ := ih (fun _ m => trust _ (.tail x m)) (fun _ m => ok _ (.tail x m))
    obtain ⟨t,m,gate,one,two⟩ := Tariff.cover (trust x (.head _)) _ (ok x (.head _)) X.length
    refine ⟨(x,t)::r,increase_grants g m gate,?_,?_⟩
    · change ((t.2.1+expense r:Nat):Rat)*_ ≤ fee1 x+sumOn Y fee1+_
      rw [Rat.natCast_add,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat];grind
    · change ((t.2.2.1+reserve r:Nat):Rat)*_ ≤ fee2 x+sumOn Y fee2+_
      rw [Rat.natCast_add,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat];grind

def value1 (t : Record V) := (exactData t).1
def value2 (t : Record V) := (exactData t).2

def realized (a : V → Tariff) (w : Series V) (r : Bundle V) :=
  ∀ t ∈ r, Tariff.PriceOK (a t.1) ((true,t.1) ∈ placements w) (value1 t) (value2 t)

theorem decode_bids (trust : ∀ x ∈ X, (a0 x).Trusted)
    (g : Grants (prices d X req a0) X w r) :
    realized a0 w r ∧ sumOn r value1 ≤ (expense r:Rat)*coin X.length ∧
      sumOn r value2=(reserve r:Rat)*coin X.length := by
  have spec (t : Record V) (m : t ∈ r) :=
    (trust t.1 (g.assigns.subset (List.mem_map.mpr ⟨t,m,rfl⟩))).encoded (g.choice t m)
  refine ⟨?_,?_,?_⟩
  · intro t m
    have h := (spec t m).1
    exact ⟨h.1,fun no => h.2 (fun q => no (g.gated _ m q))⟩
  · rw [expense,←Join.cost_count,←sum_scale]
    exact sumOn_mono _ (fun t m => (spec t m).2.2.2.1)
  · rw [reserve,←Join.cost_count,←sum_scale]
    exact sumOn_congr _ (fun t m => (spec t m).2.2.2.2)

variable [DecidableEq V]
theorem price_offer (sparse : Geo.Light d X spec.K) (nd : X.Nodup)
    (accuracy : spec.eps=pairTolerance) (bounds : ∀ x ∈ X, ∀ y ∈ X, d.d x y ≤ 9/40)
    (trust : ∀ x ∈ X, (a0 x).Trusted) (h : Routing X req o j w)
    (bids : localLaw a0 w fee1 fee2 X) (cap : work d w ≤ 2*C) (base : 1 ≤ (1+6*Geo.tau)*C) :
    ∃ z ∈ pairBook (prices d X req a0) X o j spec,
      Routing X req o j z.1 ∧ (∀ c, toll d c z.1 ≤ toll d c w+trackSlack*C) ∧
      (z.2.map Prod.fst).Perm X ∧ realized a0 z.1 z.2 ∧
      sumOn z.2 value1 ≤ sumOn X fee1+trackSlack*C ∧ sumOn z.2 value2 ≤ sumOn X fee2+trackSlack*C := by
  have ok : Serviceable (prices d X req a0) X spec :=
    ⟨accuracy,rfl,prices_limited bounds req trust,nd,sparse⟩
  obtain ⟨r,g,low,high⟩ := encode_comparison d req X trust bids
  have inTable : Matches (prices d X req a0) X o j (w,r) := ⟨⟨h.visits,g⟩,h.fixed⟩
  obtain ⟨z,m,k⟩ := retained ok inTable cap base
  have choose := (pair_live nd m).1
  have valid := choose.usable.choices
  obtain ⟨v,a,b⟩ := decode_bids trust valid
  have lim := Rat.le_trans (partial_limit X.length) (accumulated base).2
  have q := Rat.le_of_lt (coin_pos X.length)
  have p1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (show expense z.2 ≤ expense r from k.index₁)) q
  have p2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (show reserve z.2 ≤ reserve r from k.index₂)) q
  exact ⟨_,m,choose.route,k.travel,valid.assigns,v,by grind,by grind⟩

end OnlineRTSP.Route
