import RP.SF165.Supply.Bias.Terms

/-! The register distinguishes all the timely restrictions at J.
In particular the projection of a special mixed occurrence is
different from that of the final pure row, including when the latter
has no physical user label. -/
namespace R65.Supply.Bias
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open scoped Classical

open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub finalMask)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene.Brief (otherBasic nonSingle singleTime more two_parts mixed)
open R67.Guard (clip clip_eq)
open Ledger (Round Registers stage special)
open Rebate (Hold Fav)

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    {g : Net V E D} {P F : Finset E} {R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j H : Mask D} {I B S : Finset (Mask D)}
    {s₀ : Mask D → ℚ} {τ : ℚ} {L : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {a : Scene g P F h Y T}
    {z : Mask D → Rate.Action} {Z : Finset (TrialID V E)}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}


theorem faithful_basic (N : Registers a) (J : Finset V) :
    faithful (clip (N.names J)) (rows id (a.pureWords J)) :=
  Guard.preserve _ (N.sub J) (Ledger.injection a J)

theorem comparable (N : Registers a) (hi : i ∈ a.pureWords J) (hj : j ∈ a.pureWords J)
    (he : clip (N.names J) i=clip (N.names J) j) : i=j := by
  apply sub_eq_zero.mp
  apply faithful_basic N J
  · exact Submodule.sub_mem _ (row_mem id hi) (row_mem id hj)
  rw [map_sub,he,sub_self]

theorem active (N : Registers a) (hi : i ∈ a.pureWords J) : clip (N.names J) i≠0 :=
  fun h => R67.Net.label_ne a.history (basic_label hi) (faithful_basic N J _ (row_mem id hi) h)

theorem nonempty_special (N : Registers a) (hs : special a J o) :
    clip (N.names J) (letter g o) ≠0 := by
  obtain ⟨d,hd,hn⟩ := a.pivots hs.2.2.1 hs.2.1
  intro he
  have hx := (clip_eq _).mp (he.trans (map_zero _).symm)
  exact hn (hx _ (N.sub J hd))

theorem distinct_special (N : Registers a) (hh : Hold g P F h T J) (hs : special a J o) :
    clip (N.names J) (letter g o) ≠ clip (N.names J) (finalMask g P F T J) := by
  intro he
  let H := finalMask g P F T J
  have hb := basic_head a hh
  have hz : letter g o-H ∈ rows id (Era.Season.present g P F T a.cap J) := by
    apply Submodule.sub_mem
    · exact row_mem id (a.maybe_member (hs.2.2.1 J))
    exact row_mem id (a.maybe_member ((mem_filter.mp hb).2.1.1 J))
  have hv : ∀ d ∈ a.pivot J,(letter g o-H) d=0 :=
    fun d hd => sub_eq_zero.mpr ((clip_eq _).mp he d (N.sub J hd))
  apply hs.2.2.2.2.2
  funext d
  by_cases hd : g.target P F d=J
  · have ht := (a.basis J).detects _ hz hv _ hd
    simpa only [R67.Net.isolate,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left hd] using
      (show letter g o d=H d from sub_eq_zero.mp ht)
  have ht : H d=0 := by
    by_contra hn
    exact hd (Ledger.on_owner a hb d hn)
  simp only [R67.Net.isolate,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right hd]
  exact ht.symm

omit [DecidableEq D] in
theorem no_mix (hs : special a J o) : letter g o ∉ a.pureWords J := by
  intro hi
  have ht : 1 < (owners g P F (letter g o)).card := hs.1
  rw [(mem_filter.mp hi).2.2,card_singleton] at ht
  exact lt_irrefl _ ht

end
end R65.Supply.Bias
