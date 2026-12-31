import RP.SF165.Ledger.IncidenceMass
import RP.SF165.Ledger.WholeIdle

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

def custom (a : Season.Scene g P F h Y T) (J : Finset V) (f : Occ V E → ℚ) (o : Occ V E) :=
  if letter g o ∈ a.pureWords J then f o else 0

def gross (g : Net V E D) (P : Finset E) (h : History E)
    (s : Mask D → ℚ) (i : Mask D) := s i*g.publicTime P h i

def leverage (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action)
    (J : Finset V) (i : Mask D) :=
  if i = finalMask g P F T J then scalePay a z J*g.publicTime P h i else 0

def debit (a : Season.Scene g P F h Y T)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action)
    (J : Finset V) (f : Occ V E → ℚ) (i : Mask D) :=
  total (timesOf g T i) f + activeTime a z J*gross g P h s₀ i - ticket a s₀ z i -
    (stage a z J).x*flatPrice g P F h T i -
    leverage a z J i - penalty g P F h T L J i

def finalRate (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action)
    (J : Finset V) := Cfg.a+adj a z J

structure Day (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (τ : ℚ) (z : Mask D → Rate.Action) (J : Finset V)
    (f : Occ V E → ℚ) : Prop where
  nn : ∀ o ∈ book g T,letter g o ∈ a.pureWords J → 0 ≤ f o
  endp : Rebate.Hold g P F h T J → ∀ o ∈ book g T,
    letter g o=finalMask g P F T J → finalRate a z J ≤ f o
  free : ¬Rebate.Hold g P F h T J → ∀ o ∈ book g T,letter g o ∈ a.pureWords J →
    Rate.pureBase ≤ f o
  marked : ∀ r ∈ T,∀ U ∈ g.active r.old,word g U ∈ a.pureWords J →
    senior g P F h T r J → a.normal r U →
    (∃ d,finalMask g P F T J d≠0 ∧ word g U d≠0) → finalRate a z J/4 ≤ f ⟨r,U⟩
  covered : ∀ r ∈ T,senior g P F h T r J → ∀ A ⊆ g.active r.old,
    (∀ U ∈ A,a.normal r U ∧ owners g P F (word g U)={J}) →
    Rebate.Short g A (finalMask g P F T J) →
      finalRate a z J ≤ ∑ U ∈ A,f ⟨r,U⟩
  net : (∑ i ∈ a.pureWords J,debit a L s₀ z J f i)+total (book g T) (specialPay a z J) ≤
    (stage a z J).y*limitPrice a J R s₀ L τ z

omit [DecidableEq D] in
theorem advance_eq (a : Season.Scene g P F h Y T) (J : Finset V) (z : Mask D → Rate.Action) :
    (∑ i ∈ a.pureWords J,leverage a z J i) = adj a z J * (2*age g P F T J) := by
  by_cases hj : Rebate.Hold g P F h T J
  · rw [show (∑ i ∈ a.pureWords J,leverage a z J i) =
        ∑ i ∈ a.pureWords J,if i=finalMask g P F T J then scalePay a z J*g.publicTime P h i else 0
        from rfl,sum_ite_eq',ite_eq_left (basic_last a (Rebate.last a.clock hj))]
    exact credit_time hj
  simp only [leverage,(adjust_off (a:=a) (z:=z) hj).1,(adjust_off (a:=a) (z:=z) hj).2,
    zero_mul,ite_self,sum_const_zero]

omit [DecidableEq D] in
theorem basic_private (a : Season.Scene g P F h Y T) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hv : a.normal r U) (ho : owners g P F (word g U)={J}) :
    word g U ∈ a.pureWords J :=
  mem_filter.mpr ⟨appears_public a.clock hr hu,
    ⟨(a.usual hr hu hv (ho.symm ▸ mem_singleton_self _)).1,card_eq_one.mpr ⟨_,ho⟩⟩,ho⟩

omit [DecidableEq D] in
theorem masked_sum (a : Season.Scene g P F h Y T) (J : Finset V) (f : Occ V E → ℚ) :
    (∑ i ∈ exclusive g P F h J,total (timesOf g T i) (custom a J f)) =
      ∑ i ∈ a.pureWords J,total (timesOf g T i) f := by
  rw [tag_mass a.clock (exclusive g P F h J) (filter_subset ..),
    tag_mass a.clock (a.pureWords J) (filter_subset ..)]
  apply total.eq
  intro o _
  by_cases hi : letter g o ∈ a.pureWords J
  · have hq : letter g o ∈ exclusive g P F h J :=
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩
    rw [ite_eq_left hq,ite_eq_left hi,custom,ite_eq_left hi]
  simp only [custom,ite_eq_right hi,ite_self]

end
end R65.Ledger
