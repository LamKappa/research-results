import Candidate.Offline2087.TwoPlans
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Channel Offer Quota Island

open Tail (a z cap)
variable {C V : Type} [DecidableEq C] [DecidableEq V]
    {r : Roll C V} {t : Circle.Cell} {u : Tape V} {i : ArcId V}
    {g : Paint C V} {claim : V → C}

def choose (r : Roll C V) (u : Tape V) :=
  if r.s<1 ∧ 1-r.s≤r.h then schedule r (elected r u) else r.simple

theorem div_mono {n G : Rat} (u : 0≤n) (p : cap≤G) : n/G≤n/cap := by
  have b := cap_pos
  have t : 0<G := by grind
  have k : 0≤n/cap := by
    rw [Rat.div_def];exact Rat.mul_nonneg u (Rat.le_of_lt (Rat.inv_pos.mpr b))
  apply Rat.le_of_mul_le_mul_right _ t
  rw [Rat.div_mul_cancel (Rat.ne_of_gt t)]
  have q := Rat.mul_le_mul_of_nonneg_left p k
  rw [Rat.div_mul_cancel (Rat.ne_of_gt b)] at q
  exact q

theorem value : Tail.Q cap = a+cap+limit ∧ a+cap+limit<Tail.main ∧ 2-a≤Tail.main := by
  decide +kernel

omit [DecidableEq C] [DecidableEq V] in
theorem combine_price {H F : Rat} (n : 0≤F) (p : 0≤H)
    (b : gross r+F/cap≤cap+3*H+limit) {paid : Rat}
    (cheap : paid≤(1-r.s)*(1-r.s)/r.h)
    (saved : paid≤F/gross r+2*H)
    (small : r.s<1) (room : 1-r.s≤r.h) (a₀ : a≤r.s) :
    r.s+r.h+paid≤Tail.main+5*H := by
  have z₁ := value.2.1
  by_cases k : cap≤gross r
  · have h := div_mono n k
    have e : r.s+r.h=a+gross r := by unfold gross;grind
    grind
  have ne : 0≤r.s-a := by grind
  have t : Tail.Branch (gross r) (r.s-a) (r.s+r.h+paid) := by
    have e : gross r-(r.s-a)=r.h := by unfold gross;grind
    have f : a+(r.s-a)=r.s := by grind
    apply Tail.Branch.rotate (by rw [f];exact small) (by rw [e,f];exact room)
    rw [e,f];grind
  have low := Tail.actual_branch _ _ _ ne t
  have q := (Tail.monotone_and_slope (gross r) cap (by grind)).1
  rw [value.1] at q;grind

omit [DecidableEq C] [DecidableEq V] in
theorem simple_price {H F : Rat} (n : 0≤F) (p : 0≤H)
    (b : gross r+F/cap≤cap+3*H+limit) (a₀ : a≤r.s)
    (no : ¬(r.s<1 ∧ 1-r.s≤r.h)) :
    max 1 r.s+r.h≤Tail.main+5*H := by
  have z₁ := value.2
  have v : 0≤F/cap := by
    rw [Rat.div_def];exact Rat.mul_nonneg n (Rat.le_of_lt (Rat.inv_pos.mpr cap_pos))
  unfold gross at b
  grind

theorem allowance {m D P : Rat} (n : 0≤m) (d : 0≤D) (p : 0≤P) :
    Tail.main+5*P+(Pre.reserve m D P+2*m*D)≤
      Tail.main+Tail.allowance m D P - 2*m*P := by
  have := Rat.mul_nonneg n d;have := Rat.mul_nonneg n p
  unfold Tail.allowance Pre.reserve Tail.q Tail.p
  grind

theorem bounded (h : r.Base) (p : r.Compared g claim) (v : Useful r u)
    (source : r.ρ=1) (unit : via r.b.d r.entry r.entry r.road=r.h)
    (budget : gross r+penalty r.b u/cap≤cap+3*r.b.price+limit)
    (post : r.reserve≤r.b.reserve) (base : r.add≤r.b.reserve) :
    r.b.Complete (choose r u) r.b.quota := by
  have k : Tail.main+5*r.b.price+r.b.reserve≤r.b.quota :=
    allowance (show 0≤r.b.width from Rat.natCast_nonneg) h.good.diameter r.b.price_nonneg
  have n := penalty_nn r.b u
  have z := r.b.price_nonneg
  rw [choose];split
  · next y =>
    have live : r.Long := ⟨h,y.1,y.2,by rw [source];exact Rat.le_refl,by rw [source,unit,Rat.one_mul]⟩
    obtain ⟨actual,e,d⟩ := best_of_two live v p
    have t := combine_price n z budget e d y.1 y.2 v.fromA
    apply actual.weaken;grind
  · next y =>
    have t := simple_price n z budget v.fromA y
    apply h.simple.weaken;grind

variable {b : Town C V}
    {q : Color.Fraction C V} {t : Circle.Cell}
    {x y : V} {K : Nat}


attribute [local irreducible] main path earlier h₁ e₀ s₁
theorem variant (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q)
    (m : b.Model g claim K) :
    b.Complete (choose (revisit b q K) (forest b q)) b.quota := by
  have compared : (revisit b q K).Compared g claim :=
    ⟨m.odd,m.linked,m.service,m.opens,m.late,m.length,m.cost⟩
  have md := Rat.mul_nonneg (show 0≤b.width from Rat.natCast_nonneg) h.diameter
  have dn := h.diameter
  have margin := h.margin
  have price := (residual_ok h v big).2
  rw [←prices] at price
  apply bounded (ready h v big K) compared (original h v big K) rfl
  all_goals simp only [revisit,Roll.reserve,Roll.add,s₁,gross]
  · exact (path_ok h v big).1
  · unfold debt at price;grind
  all_goals unfold Town.reserve Town.width;unfold Town.width at md margin;grind
end Offline2087.Follow
