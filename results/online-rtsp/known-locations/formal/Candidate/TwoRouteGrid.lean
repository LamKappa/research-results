import Candidate.ShortPlan
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}
variable {o j : V} {K : Rat} {spec : Accuracy}


def travelScale (n : Nat) := 10^17*(n+1)*(n+1)
def coin (n : Nat) := 1/(travelScale n:Rat)
def maxUnit (n : Nat) := 100*travelScale n+1
def pairTolerance : Rat := 1/10^16
def trackSlack : Rat := 1/10^14

def endpoints (o j : V) : List (Port V) := [(true,o,j),(false,j,o)]

structure Matches (P : Rules V) (X : List V) (o j : V) (p : Plan V) : Prop where
  usable : Legal P X p
  fixed : signature p.1=endpoints o j

theorem Matches.len (t : Matches P X o j p) : p.1.length=2 := by
  rw [←portSize,t.fixed];rfl

theorem Matches.pair (t : Matches P X o j p) :
    ∃ a b : Leg V, p.1=[a,b] ∧ port a=(true,o,j) ∧ port b=(false,j,o) := by
  have y := t.fixed
  generalize p.1=w at y ⊢
  cases w with
  | nil => simp [signature,endpoints] at y
  | cons a l =>
    cases l with
    | nil => simp [signature,endpoints] at y
    | cons b l =>
      simp only [signature,List.map_cons,endpoints,List.cons.injEq,List.map_eq_nil_iff] at y
      exact ⟨a,b,by rw [y.2.2],y.1,y.2.1⟩

theorem travel_pos (n : Nat) : 0 < (travelScale n:Rat) :=
  Rat.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide +kernel) (Nat.zero_lt_succ _))
    (Nat.zero_lt_succ _))

theorem travel_payment (n : Nat) : coin n * (travelScale n:Rat)=1 :=
  Rat.div_mul_cancel (Rat.ne_of_gt (travel_pos n))

theorem coin_pos (n : Nat) : 0 < coin n := by
  apply (Rat.mul_lt_mul_right (travel_pos n)).mp
  rw [Rat.zero_mul,travel_payment];grind

theorem coin_limit (n : Nat) : (10*(n:Rat)+4)*coin n ≤ pairTolerance := by
  apply Rat.le_of_mul_le_mul_right _ (travel_pos n)
  rw [Rat.mul_assoc,travel_payment,Rat.mul_one,travelScale]
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  have z : 0 ≤ (n:Rat) := Rat.natCast_nonneg
  have u := Rat.mul_nonneg z z
  have q : pairTolerance*(10^17:Nat)=10 := by decide +kernel
  rw [←Rat.mul_assoc,←Rat.mul_assoc,q]
  grind

theorem accumulated (cash : 1 ≤ (1+6*Geo.tau)*C) :
    pairTolerance*(2*C)+pairTolerance ≤ trackSlack*C ∧
    pairTolerance ≤ trackSlack*C := by
  have t : 0<(1+6*Geo.tau) := by decide +kernel
  have h : 0≤C := Rat.le_of_mul_le_mul_left (by rw [Rat.mul_zero];grind) t
  have small : (1+6*Geo.tau) ≤ 2 := by decide +kernel
  have e := Rat.mul_le_mul_of_nonneg_right small h
  have a := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ 2*C by grind)
    (show 0≤pairTolerance by decide +kernel)
  have b := Rat.mul_le_mul_of_nonneg_right (show 4*pairTolerance ≤ trackSlack by decide +kernel) h
  have c := Rat.mul_nonneg (show 0≤pairTolerance by decide +kernel) h
  grind

theorem partial_limit (n : Nat) : (n:Rat)*coin n ≤ pairTolerance := by
  have := Rat.natCast_nonneg (a:=n)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt (coin_pos n))) (coin_limit _)

variable [DecidableEq V]

theorem Matches.short (t : Matches P X o j p) (nd : X.Nodup) : Matches P X o j (shorten X p) :=
  ⟨t.usable.short nd,(shrink_sig ..).trans t.fixed⟩

theorem Matches.slot (t : Matches P X o j p) (nd : X.Nodup) :
    slots X (shorten X p) ≤ places X.length ∧
      (roads (shorten X p).1).length+slots X (shorten X p) ≤ 10*X.length+4 := by
  have h : (placements (shorten X p).1).length ≤ p.1.length*(X.length+1) :=
    shrink_count nd t.usable.route
  rw [t.len] at h
  have v := count (shorten X p).1
  rw [(t.short nd).len] at v
  unfold slots places;omega

def pairBook (P : Rules V) (X : List V) (o j : V) (spec : Accuracy) :=
  let all := book P X spec 2 (places X.length) (maxUnit X.length)
  (all.filter (fun z => decide (signature z.1=endpoints o j))).map (shorten X)

theorem pair_live (nd : X.Nodup) (m : z ∈ pairBook P X o j spec) :
    Matches P X o j z ∧ ∀ v ∈ z.1, simple X v := by
  obtain ⟨g,e,rfl⟩ := List.mem_map.mp m
  have data := List.mem_filter.mp e
  have h := solve_safe P spec.q (places X.length) (maxUnit X.length) spec.rounds 2 X _ data.1
  have path : Matches P X o j g := ⟨h,of_decide_eq_true data.2⟩
  exact ⟨path.short nd,simple_output nd _⟩

end OnlineRTSP.Route
