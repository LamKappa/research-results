import RP.SF165.Ledger.FloorMap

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
open Supply.Pins.Measurement (uses core)
variable {B : Finset (Mask D)} {H : Mask D}

variable {c : Card D} {sp ask : Finset (Mask D)} {o' : Occ V E}

open R67.Era.Season.Scene.Brief (single_nn non_nn nonnegative_more no_one_time)
open Supply.Bias (faithful_basic)
variable {A : Finset (Finset V)}


def partner (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V)
    (i : Mask D) := i + finalMask g P F T J

/-- A full word lacking a real complementary direction is harmless in
the ordering test, even when the word itself carries the pivot name. -/
def sideRows (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) (J : Finset V) :=
  (otherBasic a J).filter fun i => a.edgeLabel i ∧
    (i (L.packet (finalMask g P F T J) Supply.center)=0 ∨ ¬a.edgeLabel (partner g P F T J i))

structure Model (a : Season.Scene g P F h Y T) (R : Finset D)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (τ : ℚ) (z : Mask D → Rate.Action)
    (J : Finset V) (c : Card D) : Prop where
  diagram : Diagram a R L s₀ z J (sideRows a L J) c
  payable : Margin a R L s₀ τ z J c
  funds : Firing a R s₀ z J c

variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}
    (M : Round a Z b key L s₀ τ z)
    (hJ : Rebate.Hold g P F h T J) (hP : Rebate.Fav g P F h T J)

include M in
theorem one_direction (h₀ : finalMask g P F T J ∈ L.enabled) :
    ∀ i ∈ sideRows a L J, ∀ j ∈ sideRows a L J,i+j ≠ finalMask g P F T J := by
  intro i hi j hj he
  have ht := M.book.exposed.law.marks _ h₀ Supply.center

  obtain ⟨_,hi₀,hi'⟩ := mem_filter.mp hi
  obtain ⟨_,hj₀,hj'⟩ := mem_filter.mp hj
  have h₁ : partner g P F T J i=j := by
    rw [partner,←he,←add_assoc,Binary.twice,zero_add]
  have h₂ : partner g P F T J j=i := by
    rw [partner,←he,add_comm i j,←add_assoc,Binary.twice,zero_add]
  have h₃ := hi'.resolve_right (fun hn => hn (h₁.symm ▸ hj₀))
  have h₄ := hj'.resolve_right (fun hn => hn (h₂.symm ▸ hi₀))
  have hx := congrFun he (L.packet (finalMask g P F T J) Supply.center)
  rw [Pi.add_apply,h₃,h₄,zero_add] at hx
  exact ht hx.symm

include M hJ in
theorem dealer [Nonempty V] (ok : Authorized) (N : Registers a) :
    ∃ c : Card D,Diagram a (N.names J) L s₀ z J (sideRows a L J) c ∧
      Margin a (N.names J) L s₀ τ z J c := by
  by_cases hp : (stage a z J).plain
  · exact ⟨cardAll D,.inl ⟨hp,all_easy D⟩,finance M hJ N (.inl hp)⟩
  obtain ⟨hl,_,h₀⟩ := upgrade_on M hJ hp
  have he := basic_last a (Rebate.last a.clock hJ)
  have h₁ : sponsors a L s₀ z J ⊆ a.pureWords J :=
    (filter_subset ..).trans (erase_subset ..)
  have h₂ : finalMask g P F T J ∉ sponsors a L s₀ z J :=
    fun hi => (mem_erase.mp (mem_filter.mp hi).1).1 rfl
  have h₃ : sideRows a L J ⊆ a.pureWords J :=
    (filter_subset ..).trans (erase_subset ..)
  obtain ⟨c,hc,ht⟩ := ok a.minimal a.routing he h₀ (Supply.Bias.active N he)
    (faithful_basic N J) h₁ h₂ h₃ (one_direction M hl)
    (fun i hi => mul_nonneg (M.prices i (mem_filter.mp hi).1).1 (g.public_nn ..))
    (fun e _ => mass_nn a J e) (ceiling M N J)
  exact ⟨c,.inr ⟨hp,h₀,hc⟩,finance M hJ N (.inr ht)⟩

end
end R65.Ledger
