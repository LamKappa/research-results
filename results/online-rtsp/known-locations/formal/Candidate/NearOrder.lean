import Candidate.OneRoute
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}

variable {o : V} {l : List V} {spec : Accuracy} {P : Rules V}

theorem single_clock {z : Plan V} (h : (o::l).Perm X) (pos : 0 < Geo.diameter d X)
    (t : Better (plain d X) X (straight o l) z (Geo.tau/2*work d (straight o l).1)) :
    toll d true z.1 ≤ (1+Geo.tau)*via d o o l := by
  have ⟨_,fee,cost,arcs,num,_⟩ := straight_spec h d
  have u := t.physical (oneGrid_pos pos) true
  change toll d true z.1 ≤ toll d true (straight o l).1+Geo.tau/2*work d (straight o l).1+
      (((roads (straight o l).1).length:Rat)+(slots X (straight o l):Rat))*oneGrid d X at u
  rw [fee,cost,arcs,slots,num] at u
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at u
  have := round_price h d pos
  grind

variable [DecidableEq V]
def nearOrder (d : Space V) (X : List V) (o : V) (spec : Accuracy) :=
  cheapest (via d o o) (X.erase o) (singleChoices d X o spec)

theorem near_perm (d : Space V) (X : List V) (o : V) (spec : Accuracy)
    (nd : X.Nodup) (home : o ∈ X) :
    (o::nearOrder d X o spec).Perm X := by
  have t : nearOrder d X o spec ∈ X.erase o::singleChoices d X o spec :=
    cheapest_mem _ _ _
  rcases List.mem_cons.mp t with e|m
  · rw [e];exact (List.perm_cons_erase home).symm
  · obtain ⟨a,b,r⟩ := List.mem_map.mp m
    obtain ⟨z,k⟩ := List.mem_filter.mp b
    have ok := solve_safe (plain d X) spec.q (places X.length) (resolution X.length)
      spec.rounds 1 X a z
    rw [←r]
    exact (read_single ok (of_decide_eq_true k) home nd).1

theorem near_order (h : Geo.Light d X spec.K) (accuracy : spec.eps=Geo.tau/2)
    (nd : X.Nodup) (home : o ∈ X) :
    Geo.Near d X o (nearOrder d X o spec) := by
  have perm := near_perm d X o spec nd home
  refine ⟨perm,?_⟩
  intro l ref
  by_cases zero : Geo.diameter d X=0
  · rw [zero_price perm zero,zero_price ref zero,Rat.mul_zero];exact Rat.le_refl
  have pos : 0 < Geo.diameter d X := by have := Geo.diameter_nonneg d X;grind
  have grid : 0 < (plain d X).grid := oneGrid_pos pos
  have out := book_correct (spec:=spec) (P:=plain d X) h grid (plain_cost pos) nd 1 (places X.length)
  obtain ⟨sig,_,_,_,_,cap⟩ := straight_spec ref d
  obtain ⟨r,m,u⟩ := out.2 (straight_legal ref d) (Nat.le_refl 1) cap
  have shape := u.exactPorts.trans sig
  obtain ⟨_,c⟩ := read_single u.legal shape home nd
  have use : recordFirst (X.erase o) (onePass o r) ∈ singleChoices d X o spec :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,decide_eq_true shape⟩,rfl⟩
  have f := cheapest_le (via d o o) (X.erase o) (singleChoices d X o spec)
    (List.mem_cons.mpr (.inr use))
  rw [accuracy] at u
  exact Rat.le_trans f (Rat.le_trans c (single_clock ref pos u))

theorem close_to_best {K : Rat} (k : 0 ≤ K) (h : Geo.Light d X K)
    (nd : X.Nodup) (home : o ∈ X) :
    Geo.Near d X o (nearOrder d X o (halfAccuracy K k)) :=
  near_order (spec:=halfAccuracy K k) h rfl nd home

end OnlineRTSP.Route
