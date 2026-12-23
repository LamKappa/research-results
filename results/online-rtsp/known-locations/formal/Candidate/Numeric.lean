import Candidate.ProbePoint

namespace OnlineRTSP.Deterministic
def danger (g : Area) : List Probe :=
  (rays g).map Probe.ray ++ slots.map Probe.price
def margin (g : Area) (B : Rat) (r : Request) (o : List Nat) (w : Nat) :=
  peakFrom 0 ((danger g).map (payments B r o (unpackCombo 16 w)))

def numeric (g : Area) (B : Rat) (r : Request) (o : List Nat) (w : Nat) : Bool :=
  let Z := margin g B r o w
  g.corners.all fun s =>
    decide (payments B r o (unpackCombo 16 w) (.corner s) + 9*Z < 0)

/-- A single syntactic Boolean check for the actual available package.
    Every linearization of the same test is covered. -/
theorem numeric_valid {g : Area} {B : Rat} {r : Request} {o : List Nat} {w : Nat}
    (v : numeric g B r o w = true) : g.certifies B r o w := by
  intro b h
  let Z := margin g B r o w
  let cost := payments B r o (unpackCombo 16 w)
  have m := peak_spec 0 ((danger g).map cost)
  have each (p : Probe) (mp : p ∈ danger g) : p.exact b ≤ Z :=
    Rat.le_trans (weighted_upper h p) (m.2 (cost p) (List.mem_map.mpr ⟨p,mp,rfl⟩))
  refine ⟨Z,m.1,slots_cover ?_,rays_suffice ?_,?_⟩
  · intro a idx
    exact each (.price a) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,idx,rfl⟩)))
  · intro a idx
    exact each (.ray a) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,idx,rfl⟩)))
  · intro q member
    have hit := Area.lists_all member
    have bound : cost (.corner q)+9*Z < 0 :=
      of_decide_eq_true (List.all_eq_true.mp v q hit)
    have e : b.form.value q ≤ cost (.corner q) := weighted_upper h (.corner q)
    grind

def selectedCheck (g : Area) (B : Rat) (r : Request) (o : List Nat) : Bool :=
  match access r o with
  | none => false
  | some w => numeric g B r o w

def menuCheck (g : Area) (B : Rat) (r : Request) :=
  (scenarios r.menu.ask).all (selectedCheck g B r)

theorem menu_sufficient {g : Area} {B : Rat} {r : Request} {o : List Nat}
    (h : menuCheck g B r = true) (ord : Reachable r.menu.ask o)
    (w : Nat) (m : access r o = some w) : g.certifies B r o w := by
  have hit := List.all_eq_true.mp h o (reachable_covered ord)
  rw [selectedCheck,m] at hit
  exact numeric_valid hit

variable {Route : Type} {p : Launch} {v : Proposal Route} {d : Rat}

theorem decision_of_numeric {o : List Nat} {live : Point} {c : Halves}
    (small : p.x ≤ 45/100) (ord : Ordered p.masses)
    (launch : p.Legal) (legal : v.Legal) (paid : Payable p v d)
    {lambda : Point} (cell : pickCell p.x p.masses = some (p.cell,lambda)) (single : Bool)
    (info : Readable (PlanId p v (active p.masses).val single) o
      (atStatus p.B (current p v d)) (actualPrices v live) c)
    (certificate : menuCheck (p.cell.area (spare p v) p.excess) p.B
      (PlanId p v (active p.masses).val single) = true) :
    ActionWitness (PlanId p v (active p.masses).val single) o
      (atStatus p.B (current p v d)) (actualPrices v live) c := by
  obtain ⟨valid,⟨scope,cert⟩,slim,m⟩ := routed_menu ord launch.1 small cell single (spare p v) p.excess
  exact dispatch_hits valid cert launch legal paid slim m info
    (menu_sufficient certificate info.order)

end OnlineRTSP.Deterministic
