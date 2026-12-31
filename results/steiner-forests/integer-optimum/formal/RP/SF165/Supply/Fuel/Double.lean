import RP.SF165.Supply.Fuel.Common

/-! For every repeated private word different from H, either the raw
account already covers half the dark reserve beyond U+ell, or the two
real edges expose a pair of non-head prices on the fixed card. -/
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

    {c : Ledger.Card D} {sp ask : Finset (Mask D)}

def gap (c : Ledger.Card D) (A : Rate.Plan) (x y : Mask D) :=
  A.ell*(c.light x+c.light y-1)+A.z*(c.dark x+c.dark y)

variable [Fintype E] [QCode V] [QCode E] [QCode D]
    (M : Round a Z b key L s₀ τ z)
include M

section

variable (hd : Diagram a R L s₀ z J ask c)
include hd

theorem dark_floor (he : e ∈ F) (he' : e' ∈ F)
    (hx : clip R (a.paths e) ≠ clip R (finalMask g P F T J))
    (hy : clip R (a.paths e') ≠ clip R (finalMask g P F T J)) :
    let A := stage a z J
    let x := clip R (a.paths e)
    let y := clip R (a.paths e')
    A.z*(c.dark x+c.dark y) ≤ gap c A x y := by
  dsimp only [gap]
  linarith only [light_floor hd M he hx,light_floor hd M he' hy]

theorem light_gap (x y : Mask D) :
    let A := stage a z J
    A.ell*(c.light x+c.light y-1) ≤ gap c A x y :=
  le_add_of_nonneg_right (mul_nonneg (M.bounds J).z
    (add_nonneg (rates hd x).2.1 (rates hd y).2.1))

theorem gap_nn (he : e ∈ F) (he' : e' ∈ F)
    (hx : clip R (a.paths e) ≠ clip R (finalMask g P F T J))
    (hy : clip R (a.paths e') ≠ clip R (finalMask g P F T J)) :
    0 ≤ gap c (stage a z J) (clip R (a.paths e)) (clip R (a.paths e')) :=
  le_trans (mul_nonneg (M.bounds J).z (add_nonneg
    (rates hd _).2.1 (rates hd _).2.1)) (dark_floor M hd he he' hx hy)

theorem dark_half (he : e ∈ F) (he' : e' ∈ F)
    (hx : clip R (a.paths e) ≠ clip R (finalMask g P F T J))
    (hy : clip R (a.paths e') ≠ clip R (finalMask g P F T J))
    (hz : 1/2 ≤ c.dark (clip R (a.paths e))+c.dark (clip R (a.paths e'))) :
    (stage a z J).z/2 ≤ gap c (stage a z J) (clip R (a.paths e)) (clip R (a.paths e')) := by
  linarith only [dark_floor M hd he he' hx hy,mul_le_mul_of_nonneg_left hz (M.bounds J).z]

end

variable (N : Registers a) (hj : Hold g P F h T J) (hp : Fav g P F h T J)
    (hd : Diagram a (N.names J) L s₀ z J ask c)
include N hj hp hd

theorem head_hit (hi : letter g o ∈ otherBasic a J) (hw : weight g F o=2)
    (he : e ∈ F) (he' : e' ∈ F) (h₀ : e ∈ crossings g F o)
    (hs : a.paths e+a.paths e'=letter g o)
    (hu : ash a (N.names J) z J c o=shadow a (N.names J) z J c e+shadow a (N.names J) z J c e')
    (hx : clip (N.names J) (a.paths e) = clip (N.names J) (finalMask g P F T J)) :
    let A := stage a z J
    A.z/2 ≤ raw a (N.names J) z J c o-(A.U+A.ell) := by
  have ht := head_exact N hj hi he he' hs hx
  have hd' := direct_income M hj hp hi hw h₀ ht
  have hy : clip (N.names J) (a.paths e') ≠ clip (N.names J) (finalMask g P F T J) := by
    intro hy
    apply Bias.active N (Bias.other.mp hi).2
    rw [←hs,map_add,hx,hy,Rate.Graph.bits_add]
  dsimp only
  linarith only [hd',(M.bounds J).far,hu,half_shadow hd M he' hy,
    zero_shadow hd M e,raw_floor M (N.names J) J c o]

theorem situations (hi : i ∈ otherBasic a J) (ho : o ∈ timesOf g T i)
    (hw : weight g F o ≠ 1) :
    let A := stage a z J
    let H := clip (N.names J) (finalMask g P F T J)
    let q := raw a (N.names J) z J c o-(A.U+A.ell)
    A.z/2 ≤ q ∨ ∃ e ∈ F,∃ e' ∈ F,
      let x := clip (N.names J) (a.paths e)
      let y := clip (N.names J) (a.paths e')
      x+y=clip (N.names J) i ∧ x≠H ∧ y≠H ∧ gap c A x y ≤ q := by
  obtain ⟨hb,rfl⟩ := mem_times.mp ho
  dsimp only
  by_cases ht : weight g F o=2
  · obtain ⟨e,he,e',he',hne,hc,hf,hs⟩ := two hb (Bias.other.mp hi).2 ht
    have hu : ash a (N.names J) z J c o=shadow a (N.names J) z J c e+
        shadow a (N.names J) z J c e' := by rw [ash,savedAt,hc,sum_pair hne]
    by_cases hx : clip (N.names J) (a.paths e)=clip (N.names J) (finalMask g P F T J)
    · exact .inl (head_hit M N hj hp hd hi ht he he' (by rw [hf];simp) hs hu hx)
    by_cases hy : clip (N.names J) (a.paths e')=clip (N.names J) (finalMask g P F T J)
    · exact .inl (head_hit M N hj hp hd hi ht he' he (by rw [hf];simp)
        ((add_comm ..).trans hs) (hu.trans (add_comm ..)) hy)
    refine .inr ⟨e,he,e',he',?_,hx,hy,?_⟩
    · rw [←hs,map_add]
    unfold gap
    linarith only [hu,raw_above M (N.names J) J c o,
      read_shadow M c hx,read_shadow M c hy]
  have hpos := width_positive a hb
  have hg : 2 < weight g F o := by omega
  left
  linarith only [wide_floor M hd hg,(M.bounds J).z]

end
end R65.Supply.Fuel
