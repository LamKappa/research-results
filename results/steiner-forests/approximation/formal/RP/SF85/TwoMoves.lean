import RP.SF85.ThirdDuration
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


def twoMove (J : Finset V) (t : Plan) : Journal V E D := fun _ i =>
  t.a*v.netAt (smallerRows g P F T J) i+t.b*v.netAt {finalMask g P F T J} i

theorem two_fair (he : ever g P F T J 2) (t : Plan) : solvent g P F T J (v.twoMove J t) :=
  ((v.balance (rest_origin a J)).mul (Rates.apos t)).add
    ((v.balance (last_origin a he)).mul (Rates.bpos t))

omit tune in
theorem plan_load (t : Plan) (d : ℚ) :
    t.c+t.charge d ≤ Rates.M d ∧ 2*t.c/3+t.charge d ≤ Rates.U d := by
  have extra (f : Plan → ℚ) : f t ≤ Rates.largest f := by
    cases t
    · exact le_max_left ..
    · exact le_max_of_le_right (le_max_left ..)
    exact le_max_of_le_right (le_max_right ..)
  exact ⟨le_max_of_le_right (extra fun t => t.load d),
    le_max_of_le_right (extra fun t => t.low d)⟩

theorem at_large (he : ever g P F T J 2) (hi : i ∈ g.labels P h) (t : Plan) (r : Era V E) :
    -t.charge (v.charged i) ≤ v.twoMove J t r i := by
  have h₁ : -4*v.charged i ≤ v.netAt (smallerRows g P F T J) i := by
    have hx := neg_le_neg (v.outgo_bound (others_size a he) i)
    rw [Nat.cast_ofNat,←neg_mul] at hx
    exact hx.trans (v.incoming_part _ hi)
  have h₂ : -v.charged i ≤ v.netAt {finalMask g P F T J} i := by
    have hx := neg_le_neg (v.outgo_bound (card_singleton (finalMask g P F T J)).le i)
    rw [Nat.cast_one,one_mul] at hx
    exact hx.trans (v.incoming_part _ hi)
  unfold twoMove Plan.charge
  linarith only [mul_le_mul_of_nonneg_left h₁ (Rates.apos t),
    mul_le_mul_of_nonneg_left h₂ (Rates.bpos t)]

theorem open_last (h₀ : kept g P F T J) (he : ever g P F T J 2)
    (hs : ¬v.selected J) (r : Era V E) :
    let i := finalMask g P F T J
    let t := v.program J
    k-offset g P h i*t.c ≤ v.normalCash i+v.twoMove J t r i := by
  intro i t
  have ht : v.outgo (smallerRows g P F T J) i ≤ 4*v.charged i := by
    simpa only [Nat.cast_ofNat] using v.outgo_bound (others_size a he) i
  have ha : v.outgo {i} i=0 := by rw [outgo,sum_singleton,v.same_zero]
  have hb : i ∉ smallerRows g P F T J := no_last g P F T J
  change _ ≤ _ + (t.a*v.netAt (smallerRows g P F T J) i+t.b*v.netAt {i} i)
  rw [netAt,ite_eq_right hb,netAt,ite_eq_left (mem_singleton_self _),ha]
  have hx : k-offset g P h i*t.c+4*t.a*v.charged i-t.b*v.debit i ≤ v.normalCash i :=
    v.standard h₀ he hs
  linarith only [hx,mul_le_mul_of_nonneg_left ht (Rates.apos t)]

theorem other_slot (he : ever g P F T J 2) (hi : i ∈ smallerRows g P F T J)
    (t : Plan) (r : Era V E) :
    (k+t.c)/2 ≤ v.normalCash i+v.twoMove J t r i := by
  have hv := (rest_origin a J).1 hi
  have ht : v.outgo (smallerRows g P F T J) i ≤ 3*v.charged i := by
    simpa only [Nat.cast_ofNat] using v.other_bound (N:=3) (others_size a he) hi
  have hb : -v.charged i ≤ v.netAt {finalMask g P F T J} i := by
    have hx := neg_le_neg (v.outgo_bound (card_singleton (finalMask g P F T J)).le i)
    rw [Nat.cast_one,one_mul] at hx
    exact hx.trans (v.incoming_part _ hv)
  rw [twoMove,netAt,ite_eq_left hi]
  linarith only [(v.by_plan hv t).1,mul_le_mul_of_nonneg_left ht (Rates.apos t),
    mul_le_mul_of_nonneg_left hb (Rates.bpos t)]

theorem large_slot (he : ever g P F T J 2) (hi : i ∈ g.labels P h)
    (t : Plan) (r : Era V E) :
    2*(k+t.c)/5 ≤ v.normalCash i+v.twoMove J t r i := by
  linarith only [(v.by_plan hi t).2,v.at_large he hi t r]

end Board
end Scene
end Season
end Era
end
end R85
