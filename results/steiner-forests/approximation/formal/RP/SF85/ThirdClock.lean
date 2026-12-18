import RP.SF85.SoloClock
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)
open Rates (Plan γ N N₅)


def thirdMove (J : Finset V) : Journal V E D := fun _ i =>
  Rates.h*v.netAt (triples g P F T J) i

theorem third_fair (J : Finset V) : solvent g P F T J (v.thirdMove J) :=
  (v.balance (triples_origin a J)).mul Rates.hpos.le

theorem third_floor (J : Finset V) (r : Era V E) (hi : i ∈ g.labels P h) :
    -Rates.P (v.charged i) ≤ v.thirdMove J r i := by
  have hl : v.outgo (triples g P F T J) i ≤ 3*v.charged i := by
    simpa only [Nat.cast_ofNat] using v.outgo_bound (triples_size g P F T J) i
  have he := (neg_le_neg hl).trans (v.incoming_part _ hi)
  unfold thirdMove Rates.P
  linarith only [mul_le_mul_of_nonneg_left he Rates.hpos.le]

theorem three_ordinary (hr : r ∈ T) (hu : U ∈ traffic g P F r J)
    (hs : soloNow g P F r J) (ht : count g P F r J=3) (hn : ¬v.selected J) :
    2*k/3 ≤ v.gift r U J + v.thirdMove J r (word g U) := by
  have hi := appears_public a.clock hr (mem_filter.mp hu).1
  have hx : word g U ∈ triples g P F T J :=
    by simp [triples,seen_any a hr hu hs ht]
  have hl : v.outgo (triples g P F T J) (word g U) ≤ 2*v.charged (word g U) := by
    simpa only [Nat.cast_ofNat] using v.other_bound (N:=2) (triples_size g P F T J) hx
  rw [v.plain_gift hr hu hn (a.singleton_owner hr hu hs) (.inr (by omega)),
    thirdMove,netAt,ite_eq_left hx]
  linarith only [(v.pay_scale hi).2.2,mul_le_mul_of_nonneg_left hl Rates.hpos.le]

theorem third_routine (hr : r ∈ T) (hu : U ∈ traffic g P F r J)
    (hn : ¬v.selected J) (ho : owners g P F (word g U)={J})
    (hx : a.regular r J ∨ count g P F r J ≤ 4) :
    k/2 ≤ v.gift r U J + v.thirdMove J r (word g U) := by
  have hi := appears_public a.clock hr (mem_filter.mp hu).1
  rw [v.plain_gift hr hu hn ho hx]
  linarith only [(v.pay_scale hi).2.1,v.third_floor J r hi]

theorem third_extra (hr : r ∈ T) (hj : J ∈ working g P F r)
    (h₀ : kept g P F T J) (h₃ : ever g P F T J 3)
    (hx : a.regular r J ∨ ¬prior g P F T r J) (hn : ¬v.selected J) (i : Mask D) :
    Rates.P (v.charged i) ≤ v.extraPrice r J i := by
  obtain ⟨_,_,h₁,_,h₂⟩ := v.types i
  rw [extraPrice,ite_eq_left h₀,ite_eq_right hn]
  split
  · exact h₁.trans h₂
  next hh =>
    split
    next hq => rw [ite_eq_left (hx.resolve_right (not_not.mpr hq))];exact h₁
    next hq =>
      have he : count g P F r J ≤ 3 := le_of_not_gt fun h =>
        hq (a.larger_before hr h₃ (.inr rfl) h)
      have := occupied_two (working_iff.mp hj)
      rw [ite_eq_left (show count g P F r J=3 by omega)]

theorem third_many (hr : r ∈ T) (hj : J ∈ working g P F r)
    (hm : ¬soloNow g P F r J) (h₀ : kept g P F T J) (h₃ : ever g P F T J 3)
    (hx : a.regular r J ∨ ¬prior g P F T r J) (hn : ¬v.selected J)
    (hu : U ∈ traffic g P F r J) :
    localDues a r J ≤ v.gift r U J + v.thirdMove J r (word g U) := by
  by_cases ho : (owners g P F (word g U)).card=1
  · have h₁ : a.regular r J ∨ count g P F r J ≤ 4 := by
      refine hx.imp_right ?_
      intro h
      exact le_of_not_gt fun hh => h (a.larger_before hr h₃ (.inr rfl)
        (lt_trans (by decide : 3<4) hh))
    apply le_trans _ (v.third_routine hr hu hn (singleton hu ho) h₁)
    unfold localDues
    split
    · exact any_day hj hm
    exact (half_pos k_pos).le
  rw [v.given_many ho]
  have hi := appears_public a.clock hr (mem_filter.mp hu).1
  linarith only [v.third_extra hr hj h₀ h₃ hx hn (word g U),v.third_floor J r hi]

end Board
end Scene
end Season
end Era
end
end R85
