import Candidate.PrizeRoute

namespace OnlineRTSP.Route
open Network

structure Tariff where
  weight : Rat
  trip : Rat
  unseen : Rat
  bill : Nat → Rat

def shares := (List.range 39).map (fun i => i+1)
def fraction (k : Nat) := (k:Rat)/40

theorem shares_spec (k : Nat) : k ∈ shares ↔ 1 ≤ k ∧ k ≤ 39 := by
  simp only [shares,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨a,t,rfl⟩;omega
  · rintro ⟨a,b⟩;exact ⟨k-1,by omega,by omega⟩

theorem fraction_span {k : Nat} (m : k ∈ shares) :
    0 < fraction k ∧ fraction k ≤ 39/40 := by
  obtain ⟨lo,hi⟩ := (shares_spec _).mp m
  have a := Rat.natCast_le_natCast.mpr lo
  have b := Rat.natCast_le_natCast.mpr hi
  rw [Rat.natCast_ofNat] at a b
  unfold fraction;grind

namespace Tariff
variable {a : Tariff} {u z t : Rat}

def top (a : Tariff) := 2*a.trip/3
def slack (a : Tariff) := 3*a.weight/2-a.trip
def minimum (a : Tariff) := min a.unseen a.top

structure Trusted (a : Tariff) : Prop where
  low : 0 ≤ a.trip
  high : a.trip ≤ 3*a.weight/2
  unseen : 0 ≤ a.unseen
  unit : a.weight ≤ 1
  waitBill : ∀ k ∈ shares, a.bill k ≤ fraction k*a.trip

def financed (a : Tariff) (u z : Rat) (k : Nat) :=
  a.bill k ≤ fraction k*(a.weight/2+u)+(1-fraction k)*(a.slack+z)

structure Bid (a : Tariff) (u z : Rat) : Prop where
  floor : a.minimum ≤ u
  top : u ≤ a.top
  extra : 0 ≤ z
  afford : ∀ k ∈ shares, a.financed u z k

theorem Trusted.nonneg (a0 : a.Trusted) : 0 ≤ a.weight := by
  have := a0.low;have := a0.high;grind

theorem Trusted.upper (a0 : a.Trusted) :
    0 ≤ a.minimum ∧ a.minimum ≤ a.top ∧ a.top ≤ a.weight ∧ 0 ≤ a.slack := by
  have := a0.low;have := a0.high;have := a0.unseen
  unfold minimum top slack;grind

theorem Trusted.direct (h : a.Trusted) (pos : 0 ≤ z) : Bid a a.top z := by
  refine ⟨h.upper.2.1,Rat.le_refl,pos,?_⟩
  intro k m
  have v := h.waitBill k m
  obtain ⟨x,y⟩ := fraction_span m
  have w := Rat.mul_nonneg (Rat.le_of_lt x)
    (show 0 ≤ a.weight/2+a.top-a.trip by have := h.high;unfold top;grind)
  have b := Rat.mul_nonneg (by grind : 0 ≤ 1-fraction k)
    (show 0 ≤ a.slack+z by have := h.upper.2.2.2;grind)
  unfold financed;grind

theorem Bid.more (h : Bid a u z) (e : z ≤ t) : Bid a u t := by
  refine ⟨h.floor,h.top,Rat.le_trans h.extra e,?_⟩
  intro k m
  have p := h.afford k m
  have left := (fraction_span m).2
  have := Rat.mul_le_mul_of_nonneg_left e (by grind : 0 ≤ 1-fraction k)
  unfold financed at p ⊢;grind

theorem Bid.clip (h : Bid a u z) (ok : a.Trusted) : Bid a u (min z (100*a.weight)) := by
  rw [Rat.min_def];split
  · exact h
  · have nn := ok.nonneg
    refine ⟨h.floor,h.top,by grind,?_⟩
    intro k m
    obtain ⟨l,b⟩ := fraction_span m
    have x := Rat.mul_le_mul_of_nonneg_left ok.high (Rat.le_of_lt l)
    have w := Rat.mul_le_mul_of_nonneg_right b nn
    have y := Rat.mul_nonneg (Rat.le_of_lt l)
      (show 0 ≤ a.weight/2+u by have := h.floor;have := ok.upper.1;grind)
    have v := Rat.mul_nonneg (by grind : 0 ≤ 1-fraction k) ok.upper.2.2.2
    have e := ok.waitBill k m
    unfold financed;grind

def ask (a : Tariff) (z : Rat) (k : Nat) :=
  (a.bill k-(1-fraction k)*(a.slack+z))/fraction k-a.weight/2

def smallest (a : Tariff) (z : Rat) := (shares.map (a.ask z)).foldr max a.minimum

theorem ask_eq {k : Nat} (m : k ∈ shares) :
    a.ask z k ≤ u ↔ a.financed u z k := by
  have pos := (fraction_span m).1
  let p := a.bill k-(1-fraction k)*(a.slack+z)
  have eq := Rat.div_mul_cancel (a:=p) (Rat.ne_of_gt pos)
  change p/fraction k-a.weight/2 ≤ u ↔ _
  unfold financed
  constructor
  · intro lim
    have := Rat.mul_le_mul_of_nonneg_right (show p/fraction k ≤ a.weight/2+u by grind)
      (Rat.le_of_lt pos)
    unfold p at *;grind
  · intro lim
    have v : p/fraction k ≤ a.weight/2+u := by
      apply Rat.le_of_mul_le_mul_right _ pos
      rw [eq];unfold p;grind
    grind

theorem maxFold (l : List Rat) (x u : Rat) :
    l.foldr max x ≤ u ↔ x ≤ u ∧ ∀ v ∈ l, v ≤ u := by
  induction l with
  | nil => simp
  | cons v l ih => rw [List.foldr_cons,List.forall_mem_cons];grind

theorem minimum_eq : a.smallest z ≤ u ↔ a.minimum ≤ u ∧ ∀ k ∈ shares, a.financed u z k := by
  rw [smallest,maxFold]
  constructor
  · rintro ⟨f,c⟩
    exact ⟨f,fun k m => (ask_eq m).mp (c _ (List.mem_map.mpr ⟨k,m,rfl⟩))⟩
  · rintro ⟨f,c⟩
    refine ⟨f,?_⟩
    intro v m;obtain ⟨k,n,rfl⟩ := List.mem_map.mp m
    exact (ask_eq n).mpr (c k n)

theorem Trusted.minimum_bid (h : a.Trusted) (pos : 0 ≤ z) : Bid a (a.smallest z) z := by
  have m := h.direct pos
  have ok := (minimum_eq (a:=a) (z:=z)).mp Rat.le_refl
  exact ⟨ok.1,minimum_eq.mpr ⟨m.floor,m.afford⟩,pos,ok.2⟩

end Tariff
end OnlineRTSP.Route
