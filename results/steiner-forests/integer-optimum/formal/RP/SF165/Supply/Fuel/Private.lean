import RP.SF165.Supply.Fuel.Single
import RP.SF165.Supply.Fuel.Double

/-! Private non-head bills. The same repeated-position guarantee works
without any condition on the multiplicity of other occurrences. -/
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

omit prec₀ in
theorem psi_floor {A : Rate.Plan} (hA : Limits A) {s : ℚ} (hs : 0 ≤ s) :
    A.rho ≤ Rate.psi s A := by
  refine le_min hA.le_far ?_
  have hy := mul_nonneg (mul_nonneg (show 0 ≤ Cfg.portion by norm_num [Cfg.portion]) hs) hA.z
  linarith only [hA.six,hy]

variable [Fintype E] [QCode V] [QCode E] [QCode D]
    (M : Round a Z b key L s₀ τ z)
include M

variable (N : Registers a) (hj : Hold g P F h T J) (hp : Fav g P F h T J)
    (hd : Diagram a (N.names J) L s₀ z J ask c)
include N hj hp hd

theorem positive (hi : i ∈ otherBasic a J) (ho : o ∈ timesOf g T i) :
    0 ≤ luck a (N.names J) s₀ z J c o := by
  by_cases hw : weight g F o=1
  · exact single_nn M N hj hd hi ho hw
  have hu : letter g o ∈ otherBasic a J := (mem_times.mp ho).2.symm ▸ hi
  apply le_trans _ (multi_floor M hd hu hw)
  rcases situations M N hj hp hd hi ho hw with ht|⟨e,he,e',he',_,hx,hy,hq⟩
  · linarith only [ht,(M.bounds J).z]
  exact (gap_nn M hd he he' hx hy).trans hq

theorem multi_outer (hi : i ∈ otherBasic a J) (hx : ¬c.inside (clip (N.names J) i))
    (ho : o ∈ timesOf g T i) (hw : weight g F o ≠ 1) :
    Rate.psi (s₀ i) (stage a z J) ≤ luck a (N.names J) s₀ z J c o := by
  have ht := situations M N hj hp hd hi ho hw
  obtain ⟨_,rfl⟩ := mem_times.mp ho
  have hr := multi_floor M hd hi hw
  have h := M.bounds J
  unfold Rate.psi
  rcases ht with ht|⟨e,he,e',he',hu,h₁,h₂,hq⟩
  · apply le_trans (min_le_left ..)
    linarith only [h.far_edge,ht,hr]
  have h₀ := (charter hd hx).proxy e he e' he' (by rw [hu];exact hx) h₁ h₂
  rcases h₀ with h₀|h₀|⟨h₀,hy⟩
  · apply le_trans (min_le_left ..)
    linarith only [h.far_edge,dark_half M hd he he' h₁ h₂ h₀,hq,hr]
  · apply le_trans (min_le_left ..)
    have hy := light_gap M hd (clip (N.names J) (a.paths e)) (clip (N.names J) (a.paths e'))
    linarith only [h.far_ell,mul_le_mul_of_nonneg_left h₀ h.ell,hy,hq,hr]
  apply le_trans (min_le_right ..)
  rw [hu] at hy
  have hp₀ := (M.prices _ (Bias.other_label hi)).1
  have hf := light_gap M hd (clip (N.names J) (a.paths e)) (clip (N.names J) (a.paths e'))
  have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy h.z) hp₀
  linarith only [mul_le_mul_of_nonneg_left h₀ h.ell,hf,hq,hz,multi_row hw hx s₀ z a J]

theorem outer (hi : i ∈ otherBasic a J) (hx : ¬c.inside (clip (N.names J) i))
    (ho : o ∈ timesOf g T i) :
    let A := stage a z J
    A.rho ≤ luck a (N.names J) s₀ z J c o ∧
      (weight g F o ≠ 1 → Rate.psi (s₀ i) A ≤ luck a (N.names J) s₀ z J c o) := by
  by_cases hw : weight g F o=1
  · exact ⟨(single_options M N hj hd hi hx ho hw).1,fun hn => (hn hw).elim⟩
  have ht := multi_outer M N hj hp hd hi hx ho hw
  exact ⟨(psi_floor (M.bounds J) (M.prices i (Bias.other_label hi)).1).trans ht,fun _ => ht⟩

theorem across (hi : i ∈ otherBasic a J) (hj' : j ∈ otherBasic a J)
    (hij : i+j=finalMask g P F T J) (hx : ¬c.inside (clip (N.names J) i))
    (hy : ¬c.inside (clip (N.names J) j)) (ho : o ∈ timesOf g T i) (ho' : o' ∈ timesOf g T j)
    (hw : weight g F o=1) (hw' : weight g F o' ≠ 1) :
    let A := stage a z J
    Rate.ds (s₀ i) A + A.rho ≤
      luck a (N.names J) s₀ z J c o + luck a (N.names J) s₀ z J c o' := by
  dsimp only
  obtain ⟨h₁,h₂,h₃⟩ := single_options M N hj hd hi hx ho hw
  have h₄ := (outer M N hj hp hd hj' hy ho').1
  have hu : letter g o' ∈ otherBasic a J := (mem_times.mp ho').2.symm ▸ hj'
  have hr := multi_floor M hd hu hw'
  have hl : Rate.ds (s₀ i) (stage a z J) ≤ (stage a z J).z/2 := min_le_left ..
  have hk : Rate.ds (s₀ i) (stage a z J) ≤
      (stage a z J).ell/6+s₀ i*(stage a z J).z/4 := min_le_right ..
  rcases situations M N hj hp hd hj' ho' hw' with ht|⟨e,he,e',he',ht,hv,hv',hq⟩
  · linarith only [h₁,hl,ht,hr]
  have hd' := (charter hd hx).double _ (single_exposed hi ho hw (N.names J)) hx e he e' he'
    (by rw [ht,←map_add,add_comm j i,hij]) hv hv'
  rcases hd' with h₀|h₀|⟨_,h₀⟩
  · exact add_le_add (hl.trans (h₂ h₀)) h₄
  · exact add_le_add (hk.trans (h₃ h₀)) h₄
  linarith only [h₁,hl,dark_half M hd he he' hv hv' h₀,hq,hr]

end
end R65.Supply.Fuel
