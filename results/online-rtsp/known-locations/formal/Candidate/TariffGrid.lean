import Candidate.Tariff
namespace OnlineRTSP.Route

def roundedUp (n : Nat) (x : Rat) := (x/coin n).ceil.toNat

theorem round_up (n : Nat) {x : Rat} (h : 0 ≤ x) :
    x ≤ (roundedUp n x:Rat)*coin n ∧ (roundedUp n x:Rat)*coin n ≤ x+coin n :=
  threshold _ _ (coin_pos n) h

theorem round_mono (n : Nat) {x y : Rat} (h : x ≤ y) :
    roundedUp n x ≤ roundedUp n y := by
  have pos := coin_pos n
  have t : x/coin n ≤ y/coin n := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    exact h
  have u := Rat.ceil_le_iff.mpr (Rat.le_trans t (Rat.le_ceil (x:=y/coin n)))
  unfold roundedUp;omega

theorem round_cap (n : Nat) {x : Rat} (h : x ≤ 100) : roundedUp n x ≤ maxUnit n := by
  have p := coin_pos n
  have v : x/coin n ≤ ((maxUnit n:Int):Rat) := by
    rw [Rat.intCast_natCast]
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
    exact Rat.le_trans h (credit_cap n)
  have h' := Rat.ceil_le_iff.mpr v
  unfold roundedUp;omega

namespace Tariff
variable {a : Tariff} {n i : Nat} {u z : Rat}

def fixedBid (a : Tariff) (n : Nat) : Ticket := (false,roundedUp n a.top,0,0,a.top,0)
def item (a : Tariff) (n j : Nat) : Ticket :=
  let price := (j:Rat)*coin n
  let u := a.smallest price
  (true,roundedUp n u,j,0,u,price)

def range (a : Tariff) (n : Nat) := roundedUp n (100*a.weight)
def options (a : Tariff) (n : Nat) := a.fixedBid n::(bins (a.range n)).map (a.item n)

def PriceOK (a : Tariff) (early : Prop) (u z : Rat) :=
  Bid a u z ∧ (¬early → u=a.top ∧ z=0)

theorem Trusted.cap (h : a.Trusted) (n : Nat) : a.range n ≤ maxUnit n :=
  round_cap _ (by have := h.unit;grind)

theorem Trusted.fixed_ok (h : a.Trusted) (early : Prop) : PriceOK a early a.top 0 :=
  ⟨h.direct Rat.le_refl,fun _ => ⟨rfl,rfl⟩⟩

theorem Trusted.encoded (h : a.Trusted) {p : Ticket} (m : p ∈ a.options n) :
    let (flag,x,y,_,u,z) := p
    PriceOK a (flag=true) u z ∧ x ≤ maxUnit n ∧ y ≤ maxUnit n ∧
      u ≤ (x:Rat)*coin n ∧ z=(y:Rat)*coin n := by
  rcases List.mem_cons.mp m with m|m
  · subst p
    have q := h.upper
    have := h.unit
    have k := round_cap n (x:=a.top) (by grind)
    exact ⟨h.fixed_ok _,k,Nat.zero_le _,(round_up n (by grind : 0≤a.top)).1,
      by rw [Rat.natCast_ofNat,Rat.zero_mul]⟩
  · obtain ⟨j,r,rfl⟩ := List.mem_map.mp m
    have pay := h.minimum_bid (Rat.mul_nonneg (Rat.natCast_nonneg (a:=j))
      (Rat.le_of_lt (coin_pos n)))
    have low := Rat.le_trans h.upper.1 pay.floor
    have up := Rat.le_trans pay.top (Rat.le_trans h.upper.2.2.1 h.unit)
    exact ⟨⟨pay,by simp⟩,round_cap _ (by grind),Nat.le_trans (bins_mem.mp r) (h.cap _),
      (round_up n low).1,rfl⟩

theorem cover (h : a.Trusted) (early : Prop) (valid : PriceOK a early u z) (n : Nat) :
    ∃ p ∈ a.options n,
      (p.1=true → early) ∧ (p.2.1:Rat)*coin n ≤ u+coin n ∧ (p.2.2.1:Rat)*coin n ≤ z+coin n := by
  have nn := Rat.le_trans h.upper.1 valid.1.floor
  by_cases y : early
  · let cost := min z (100*a.weight)
    let j := roundedUp n cost
    have eq := valid.1.clip h
    have pay : cost ≤ (j:Rat)*coin n ∧ (j:Rat)*coin n ≤ cost+coin n := round_up n eq.extra
    have reach := eq.more pay.1
    have cheaper : a.smallest ((j:Rat)*coin n) ≤ u := minimum_eq.mpr ⟨reach.floor,reach.afford⟩
    have pos := (h.minimum_bid (Rat.le_trans eq.extra pay.1)).floor
    have calc0 := (round_up n (Rat.le_trans h.upper.1 pos)).2
    have b : j ∈ bins (a.range n) := bins_mem.mpr (round_mono n (by unfold cost;grind))
    refine ⟨a.item n j,.tail _ (List.mem_map.mpr ⟨j,b,rfl⟩),fun _ => y,?_,?_⟩
    · simp only [item];grind
    · change (j:Rat)*coin n ≤ z+coin n
      have p : cost ≤ z := by unfold cost;grind
      grind
  · obtain ⟨f,g⟩ := valid.2 y
    subst u;subst z
    refine ⟨a.fixedBid n,.head _,by simp [fixedBid],(round_up n nn).2,?_⟩
    change ((0:Nat):Rat)*coin n ≤ 0+coin n
    rw [Rat.natCast_ofNat,Rat.zero_mul,Rat.zero_add];exact Rat.le_of_lt (coin_pos n)

end Tariff
end OnlineRTSP.Route
