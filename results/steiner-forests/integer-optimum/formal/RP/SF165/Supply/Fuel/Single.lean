import RP.SF165.Supply.Fuel.Common

/-! Single crossings at private non-final positions and the two stronger
claims needed when a complementary word is seen more than once. -/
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

theorem single_exposed (hi : i ∈ otherBasic a J) (ho : o ∈ timesOf g T i)
    (hw : weight g F o=1) (R : Finset D) :
    Ledger.Card.exposed F a.paths R (clip R i) := by
  obtain ⟨hb,rfl⟩ := mem_times.mp ho
  obtain ⟨e,he,_,hl⟩ := singleton hb (Bias.other.mp hi).2 hw
  exact ⟨e,he,congrArg (clip R) hl⟩

variable [Fintype E] [QCode V] [QCode E] [QCode D]
    (M : Round a Z b key L s₀ τ z)
include M

variable (N : Registers a) (hj : Hold g P F h T J) (hp : Fav g P F h T J)
    (hd : Diagram a (N.names J) L s₀ z J ask c)
include N hj hp hd

omit hp in
theorem single_nn (hi : i ∈ otherBasic a J) (ho : o ∈ timesOf g T i)
    (hw : weight g F o=1) :
    0 ≤ luck a (N.names J) s₀ z J c o := by
  obtain ⟨hb,rfl⟩ := mem_times.mp ho
  obtain ⟨e,he,hc,hl⟩ := singleton hb (Bias.other.mp hi).2 hw
  have hl' := luck_floor M hd hi
  rw [multiple,ite_eq_left hw] at hl'
  have ht := raw_above M (N.names J) J c o
  rw [ash,savedAt,hc,sum_singleton] at ht
  have hne : clip (N.names J) (a.paths e)≠clip (N.names J) (finalMask g P F T J) :=
    hl.symm ▸ apart N hj hi
  linarith only [hl',ht,half_shadow hd M he hne]

omit hp hd in
theorem single (hi : i ∈ otherBasic a J) (hx : ¬c.inside (clip (N.names J) i))
    (ho : o ∈ timesOf g T i) (hw : weight g F o=1) :
    let A := stage a z J
    let x := clip (N.names J) i
    A.ell*(c.light x-1/2)+A.z*c.dark x+A.z*c.row x*s₀ i ≤ luck a (N.names J) s₀ z J c o := by
  obtain ⟨hb,rfl⟩ := mem_times.mp ho
  obtain ⟨e,_,hc,hl⟩ := singleton hb (Bias.other.mp hi).2 hw
  have ht := raw_above M (N.names J) J c o
  rw [ash,savedAt,hc,sum_singleton] at ht
  have hne : clip (N.names J) (a.paths e)≠clip (N.names J) (finalMask g P F T J) := by
    rw [hl]
    exact apart N hj hi
  have hh := read_shadow M c hne
  dsimp only at hh
  rw [hl] at hh
  simp only [luck,multiple,ite_eq_right hx,ite_eq_left hw]
  linarith only [hh,ht]

omit hp in
theorem single_options (hi : i ∈ otherBasic a J) (hx : ¬c.inside (clip (N.names J) i))
    (ho : o ∈ timesOf g T i) (hw : weight g F o=1) :
    let A := stage a z J
    let x := clip (N.names J) i
    let y := luck a (N.names J) s₀ z J c o
    A.rho ≤ y ∧ (c.limit x → A.z/2 ≤ y) ∧ (c.joint x → A.ell/6+s₀ i*A.z/4 ≤ y) := by
  intro A x y
  have h := M.bounds J
  have hp₀ := (M.prices i (Bias.other_label hi)).1
  have hr := single M N hj hi hx ho hw
  have hz := mul_nonneg h.z (rates hd x).2.1
  have hy := mul_nonneg (mul_nonneg h.z (rates hd x).2.2) hp₀
  obtain ⟨e,he,he'⟩ := single_exposed hi ho hw (N.names J)
  have hc := charter hd hx
  have hl : 1/2 ≤ c.light x := by
    have hn := apart N hj hi
    rw [←he'] at hn
    change 1/2 ≤ c.light (clip (N.names J) i)
    rw [←he']
    exact hc.visible e he hn
  have hu : c.limit x → A.z/2 ≤ y := by
    intro hu
    change (stage a z J).z/2 ≤ luck a (N.names J) s₀ z J c o
    unfold x at *
    linarith only [hr,hy,mul_le_mul_of_nonneg_left hl h.ell,mul_le_mul_of_nonneg_left hu.2 h.z]
  refine ⟨?_,hu,?_⟩
  · have ht : c.limit x ∨ 2/3 ≤ c.light x := by
      have hn := hx
      rw [←he'] at hn
      unfold x
      rw [←he']
      exact hc.single e he hn
    rcases ht with ht|ht
    · refine le_trans ?_ (hu ht)
      unfold A
      linarith only [h.le_far,h.far_edge]
    unfold A y x at *
    linarith only [hr,h.six,mul_le_mul_of_nonneg_left ht h.ell,hz,hy]
  intro hjoint
  unfold A y x at *
  linarith only [hr,hz,mul_le_mul_of_nonneg_left hjoint.1 h.ell,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjoint.2 h.z) hp₀]

end
end R65.Supply.Fuel
