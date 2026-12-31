import RP.SF165.Ledger.Energy
import RP.SF165.Rate.Graph.Ceiling
import RP.SF165.Supply.Bias.Witness

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ w : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}

open R67.Era.Season.Scene.Brief (realUse one_floor singleTime nonSingle more two_parts young
  exclusive waiting withinOwners switchable stranded mixed position_exclusive width_positive)
open Supply.Pins (span span_time span_one fullDues wallet later live)
variable {key : Mask D → D} {z : Mask D → Rate.Action} {Q : Partition V}
    {N : Registers a} {f n : Occ V E → ℚ} {R : Finset D}

variable {g₀ : Finset V → Occ V E → ℚ}

open Supply.Period (limitPrice vacant vacant_cost vacant_timely vacant_fee)
open Supply.Pins (timelyOnly Held)

open R67.Era.Season.Scene.Brief (normalWeight ordinary_cap otherBasic normal_nn)

open R67.Guard (clip clip_eq)
open Rate.Graph
open Supply.Pins.Measurement (uses core)
variable {B : Finset (Mask D)} {H : Mask D}


def plainBit (R : Finset D) (H : Mask D) (d : D) (u : Mask D) :=
  Readout.choose R {H} (fun _ => d) 0 u
def idleBit (X Y : Mask D) : ℚ := if Y=0 then 1 else if Y=X then 0 else 1/2

omit tune in
theorem agrees_one (h₁ : H d ≠ 0) (R : Finset D) (u : Mask D) :
    pair H (plainBit R H d u)=1 :=
  Readout.programmed (A:={H}) (f:=fun _ => d) (mem_singleton_self H) h₁
    (fun _ hj hn => (hn (mem_singleton.mp hj)).elim) _

omit tune in
theorem reads_on (hd : d ∈ R) (H u : Mask D) : uses R (unitRead (plainBit R H d u)) := by
  intro i hi
  rw [unitRead_zero,plainBit,Readout.radical u (fun _ _ => hd) hi]
  simp [pair]

omit tune in
theorem rate_bit (hd : d ∈ R) (h₁ : H d ≠ 0) (i : Mask D) :
    (fair D).avg (fun u => 1-oddVal i (plainBit R H d u)) =
      idleBit (clip R H) (clip R i) := by
  rw [Mass.sub,Mass.const,idleBit]
  by_cases hx : clip R i = 0
  · have hs := (clip_eq R).mp (hx.trans (map_zero _).symm)
    have ht (u) : oddVal i (plainBit R H d u) = 0 := by
      rw [oddVal,plainBit,Readout.radical u (fun _ _ => hd) hs]
      simp [oneBit,pair]
    simp only [ite_eq_left hx,ht,Mass.const,sub_zero]
  rw [ite_eq_right hx]
  by_cases he : clip R i = clip R H
  · have ht (u) : oddVal i (plainBit R H d u) = 1 := by
      have hw : unitRead (plainBit R H d u) (i-H)=0 :=
        reads_on hd _ _ _ ((clip_eq R (y:=0)).mp (by rw [map_sub,he,sub_self,map_zero]))
      rw [map_sub,sub_eq_zero] at hw
      have hx : pair i (plainBit R H d u) = pair H (plainBit R H d u) := congrFun hw 0
      simp only [oddVal,hx,agrees_one h₁,oneBit,one_ne_zero,ite_false]
    simp only [ite_eq_left he,ht,Mass.const,sub_self]
  have hr : ∃ e ∈ R,i e ≠ H e * i d := by
    by_contra! h
    rcases bit_cases (i d) with hi|hi
    · exact hx (((clip_eq R (y:=0)).mpr (fun e he => by simp [h e he,hi])).trans (map_zero _))
    exact he ((clip_eq R).mpr (fun e he => by rw [h e he,hi,mul_one]))
  have hh := Readout.unbiased (A:={H}) (f:=fun _ => d)
    (fun _ hj hn => (hn (mem_singleton.mp hj)).elim) (mem_singleton_self H) hr 0
  unfold plainBit
  rw [hh,ite_eq_right he]
  norm_num

omit tune [DecidableEq E] in
theorem fair_revenue {fee : Mask D → ℚ} {w : E → ℚ} {K : ℚ}
    (hc : Ceiling F s R B fee w K) (hh : H ∈ B) (h₁ : clip R H ≠ 0) :
    fee H + (∑ e ∈ F,w e * idleBit (clip R H) (clip R (s e))) ≤ K := by
  have ht : ∃ d ∈ R,H d ≠ 0 := by
    by_contra! h
    exact h₁ (((clip_eq R (y:=0)).mpr h).trans (map_zero _))
  obtain ⟨d,hd,h₁⟩ := ht
  have hp (u : Mask D) :
      fee H + (∑ e ∈ F,w e*(1-oddVal (s e) (plainBit R H d u))) ≤ K := by
    have hw := hc _ (singleton_subset_iff.mpr hh) _ _ (reads_on hd H u)
      (unitRead_faithful (agrees_one h₁ R u))
    rw [sum_singleton] at hw
    apply le_trans _ hw
    apply add_le_add le_rfl
    apply le_of_eq
    apply sum_congr rfl
    intro e _
    rw [oddVal,oneBit]
    simp only [unitRead_zero]
    split <;> ring
  have hy := (fair D).mono hp
  rw [Mass.add,Mass.const,Mass.const,Mass.sums] at hy
  simp only [Mass.scale,rate_bit hd h₁] at hy
  exact hy

variable [Fintype E] [QCode V] [QCode E] [QCode D] [Nonempty V] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z)
include M in
theorem ceiling (N : Registers a) (J : Finset V) :
    Ceiling F a.paths (N.names J) (a.pureWords J) (gross g P h s₀) (mass a J)
      (limitPrice a J (N.names J) s₀ L τ z) := by
  intro B hB n f hu hf
  have hj := price_idle a J f
  have ht := Supply.Period.measured M N hB hu hf _ hj.1 hj.2
  apply le_trans _ ht
  apply add_le_add le_rfl
  apply le_of_eq
  refine Eq.trans ?_ (remaining_price a J f)
  refine sum_congr rfl fun e _ => ?_
  by_cases he : f (a.paths e) = 0 <;> simp [he]

end
end R65.Ledger
