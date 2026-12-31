import RP.SF165.Supply.Fuel.Common

/-! Mixed special positions and the final private word.
The substitute for a low dark price is a full eligible sponsor receipt. -/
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

variable [Fintype E] [QCode V] [QCode E] [QCode D]
    (M : Round a Z b key L s₀ τ z)
include M

variable (N : Registers a) (hj : Hold g P F h T J) (hp : Fav g P F h T J)
    (hd : Diagram a (N.names J) L s₀ z J ask c)
include N hj hp hd

omit hp in
theorem special_bound (ho : o ∈ book g T) (hs : special a J o) :
    ((stage a z J).U+(stage a z J).ell)/2 ≤ ash a (N.names J) z J c o := by
  obtain ⟨e,he,hc,hl⟩ := special_edge ho hs
  rw [ash,savedAt,hc,sum_singleton]
  apply half_shadow hd M he
  rw [hl,isolate_clip]
  exact Bias.distinct_special N hj hs

theorem head_rates (hi : letter g o=finalMask g P F T J) (hw : weight g F o=2)
    (he : e ∈ F) (he' : e' ∈ F) (hc : crossings g F o={e,e'})
    (hs : a.paths e+a.paths e'=finalMask g P F T J) :
    let A := stage a z J
    let x := clip (N.names J) (a.paths e)
    let y := clip (N.names J) (a.paths e')
    A.ell ≤ A.ell*(c.light x+c.light y) ∧
    A.z ≤ A.z*(c.dark x+c.dark y)+credit a z o := by
  intro A x y
  have hx : x+y=clip (N.names J) (finalMask g P F T J) := by
    rw [←hs,map_add]
  have hz : 0 ≤ A.z*(c.dark x+c.dark y) :=
    mul_nonneg (M.bounds J).z (add_nonneg (rates hd x).2.1 (rates hd y).2.1)
  rcases hd with ⟨h₀,_⟩|⟨_,_,h₁⟩
  · have h₂ : A.ell=0 := h₀.2.1
    have h₃ : A.z=0 := h₀.1
    simpa only [h₂,h₃,zero_mul,zero_add,le_refl,true_and] using M.credit_positive o
  obtain ⟨hl,hr⟩ := h₁.anchored e he e' he' hx
  refine ⟨le_mul_of_one_le_right (M.bounds J).ell hl,?_⟩
  rcases hr with h₃|⟨i,hi',h₃⟩
  · exact (le_mul_of_one_le_right (M.bounds J).z h₃).trans
      (le_add_of_nonneg_right (M.credit_positive o))
  apply le_trans _ (le_add_of_nonneg_left hz)
  have hm := (mem_filter.mp hi').1
  rcases h₃ with hl|hl
  · exact sponsor_income M hj hp hi hw (by rw [hc];simp) hi'
      (sponsor_exact N hj hm he he' hs hl)
  exact sponsor_income M hj hp hi hw (by rw [hc];simp) hi'
    (sponsor_exact N hj hm he' he ((add_comm ..).trans hs) hl)

theorem head_two (ho : o ∈ book g T) (hi : letter g o=finalMask g P F T J)
    (hw : weight g F o=2) :
    let A := stage a z J
    A.U+A.ell+A.z ≤ raw a (N.names J) z J c o := by
  intro A
  have hi' : letter g o ∈ a.pureWords J := hi.symm ▸ Bias.basic_head a hj
  obtain ⟨e,he,e',he',hne,hc,ht,hs⟩ := two ho hi' hw
  have h₀ := hs.trans hi
  have hx := congrArg (clip (N.names J)) h₀
  rw [map_add] at hx
  have hu := le_mul_of_one_le_right (M.bounds J).U (idle_pair hx)
  obtain ⟨hl,hz⟩ := head_rates M N hj hp hd hi hw he he' ht h₀
  have hr := raw_floor M (N.names J) J c o
  rw [ash,savedAt,hc,sum_pair hne] at hr
  unfold shadow unitShadow at hr
  unfold A
  linarith only [hu,hl,hz,hr,sigma_nn]

theorem head (ho : o ∈ timesOf g T (finalMask g P F T J)) :
    let A := stage a z J
    (A.U+A.ell+A.z)*multiple g F o ≤ raw a (N.names J) z J c o := by
  intro A
  obtain ⟨hb,hm⟩ := mem_times.mp ho
  by_cases hw : weight g F o=1
  · rw [multiple,ite_eq_left hw,mul_zero]
    exact raw_nn M hd o
  rw [multiple,ite_eq_right hw,mul_one]
  by_cases h₂ : weight g F o=2
  · exact head_two M N hj hp hd hb hm h₂
  have h₁ := width_positive a hb
  exact wide_floor M hd (by omega)

end
end R65.Supply.Fuel
