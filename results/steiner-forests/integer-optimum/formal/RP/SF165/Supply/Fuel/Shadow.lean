import RP.SF165.Ledger.Firing

/-! Point prices on the same card, including the non-upgrade case. -/
namespace R65.Supply.Fuel
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open scoped Classical

open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub finalMask crossings)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene.Brief (otherBasic nonSingle singleTime more two_parts mixed width_positive realUse)
open R67.Guard (clip clip_eq)
open Ledger (Round Registers stage special credit Charter Limits idleBit savedAt Diagram
  unitShadow shadow ash wide multiple raw luck sponsors leftover)
open Rebate (Hold Fav)

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    {g : Net V E D} {P F : Finset E} {R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o o' : Occ V E} {d : D} {e e' : E}
    {i j H : Mask D} {I B S : Finset (Mask D)}
    {s₀ : Mask D → ℚ} {τ : ℚ} {L : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {a : Scene g P F h Y T}
    {z : Mask D → Rate.Action} {Z : Finset (TrialID V E)}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}

    {c : Ledger.Card D} {N : Registers a} {sp ask : Finset (Mask D)}

section
omit prec₀ [DecidableEq D]

theorem idle_nn (H i : Mask D) : 0 ≤ idleBit H i := by
  unfold idleBit
  split_ifs <;> norm_num

theorem idle_floor (hx : i≠H) : 1/2 ≤ idleBit H i := by
  simp only [idleBit,ite_eq_right hx]
  split <;> norm_num

theorem idle_pair (hij : i+j=H) : 1 ≤ idleBit H i+idleBit H j := by
  by_cases hi : i=H
  · have hj : j=0 := add_left_cancel (hij.trans (hi.symm.trans (add_zero i).symm))
    have he : idleBit H j=1 := by simp [idleBit,hj]
    rw [he]
    linarith only [idle_nn H i]
  by_cases hj : j=H
  · have he : i=0 := add_right_cancel (hij.trans (hj.symm.trans (zero_add j).symm))
    have hu : idleBit H i=1 := by simp [idleBit,he]
    rw [hu]
    linarith only [idle_nn H j]
  linarith only [idle_floor hi,idle_floor hj]

end

variable (hd : Diagram a R L s₀ z J ask c)
include hd

theorem rates (i : Mask D) : 0 ≤ c.light i ∧ 0 ≤ c.dark i ∧ 0 ≤ c.row i := by
  rcases hd with ⟨_,_,hl,hd,hr,_⟩|⟨_,_,hc⟩
  · simp only [hl,hd,hr,le_refl,and_self]
  exact hc.nonneg i

theorem charter (hi : ¬c.inside i) :
    Charter F a.paths R (clip R (finalMask g P F T J)) (sponsors a L s₀ z J) ask c := by
  rcases hd with ⟨_,hc⟩|⟨_,_,hc⟩
  · exact (hi (hc.1 i)).elim
  exact hc

variable [Fintype E] [QCode V] [QCode E] [QCode D]
    (M : Round a Z b key L s₀ τ z)
include M

theorem light_floor (he : e ∈ F)
    (hn : clip R (a.paths e) ≠ clip R (finalMask g P F T J)) :
    (stage a z J).ell/2 ≤ (stage a z J).ell*c.light (clip R (a.paths e)) := by
  rcases hd with ⟨hp,_⟩|⟨_,_,hc⟩
  · simp [hp.2.1]
  linarith only [mul_le_mul_of_nonneg_left (hc.visible e he hn) (M.bounds J).ell]

theorem zero_shadow (e : E) : 0 ≤ shadow a R z J c e := by
  have h₀ := rates hd (clip R (a.paths e))
  exact add_nonneg (add_nonneg (mul_nonneg (M.bounds J).U (idle_nn ..))
    (mul_nonneg (M.bounds J).ell h₀.1)) (mul_nonneg (M.bounds J).z h₀.2.1)

omit hd in
theorem read_shadow (c : Ledger.Card D) (hn : clip R (a.paths e) ≠ clip R (finalMask g P F T J)) :
    let A := stage a z J
    let x := clip R (a.paths e)
    A.U/2+A.ell*c.light x+A.z*c.dark x ≤ shadow a R z J c e := by
  dsimp only [shadow,unitShadow]
  linarith only [mul_le_mul_of_nonneg_left (idle_floor hn) (M.bounds J).U]

theorem half_shadow (he : e ∈ F)
    (hn : clip R (a.paths e) ≠ clip R (finalMask g P F T J)) :
    ((stage a z J).U+(stage a z J).ell)/2 ≤ shadow a R z J c e := by
  linarith only [read_shadow M c hn,light_floor hd M he hn,
    mul_nonneg (M.bounds J).z (rates hd (clip R (a.paths e))).2.1]

theorem ash_nn (o : Occ V E) : 0 ≤ ash a R z J c o :=
  sum_nonneg fun e _ => zero_shadow hd M e

end
end R65.Supply.Fuel
