import RP.SF167.ClockRate
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)


def briefTime (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (J : Finset V) (i : Mask D) :=
  i ∈ lastPool g P F T J ∧ g.publicTime P h i < ε*age g P F T J
def extraSeat (J : Finset V) (b : Occ V E) :=
  weight g F b ≠ 1 ∨ B.kind (letter g b)=.capOrd ∨
    letter g b ∉ B.menu.enabled ∨ briefTime g P F h T J (letter g b)

omit [Fintype E] [DecidableEq D] in
theorem true_single (a : Scene g P F h Y T) (hb : b ∈ book g T) (hw : weight g F b=1) :
    a.edgeLabel (letter g b) := by
  have hh : b ∈ allSingle g F T := mem_filter.mpr ⟨hb,Net.onlyOne_iff.mpr hw⟩
  obtain ⟨e,he,_,hx⟩ := Net.first_crossing (funded a.clock a.history) a.routing hh
  exact ⟨e,he,hx⟩

theorem sends_to (h₀ : B.sent j) (hh : j ≠ i) (hn : i (B.firstName j)≠0)
    (hi : i ∈ B.menu.enabled) (hu : B.kind i ≠ .capOrd) : Price.floorV ≤ B.v i := by
  have ht : B.panel.told A B.sets i := ⟨j,h₀,hh,hn⟩
  have hp : i ∈ B.panel.eligible := hi
  have h₁ := B.law.listed hi
  obtain ⟨hx,hy⟩ := B.panel.signal A (B.panel.optimal A).1 h₁ ht
  have h₂ := B.panel.usable_hit hp hx
  have he : B.kind i=.ordinary ∨ B.kind i=.alerted := by
    have hv : B.kind i=.ordinary ∨ B.kind i=.alerted ∨ B.kind i=.capOrd := by
      rw [kind,Price.Board.kind,Price.chooseKind,hy,decide_eq_true (And.intro ht hp)]
      simp only [Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> simp
    exact hv.imp_right (fun h => h.resolve_right hu)
  obtain ⟨_,_,_,_,h₃,h₄,_⟩ := (B.price_ok h₁).range
  rcases he with h₀|h₀
  · exact h₃ h₀ h₂
  exact (h₄ h₀).symm.le

theorem nominee (ht : t ∈ T) (hp : privateTime g P F t J)
    (hu : U ∈ goodSites g P F T t J)
    (hw : W ∈ goodSites g P F T t J)
    (hc : count g P F t J ≤ 4)
    (he : word g U + word g W=finalMask g P F T J)
    (h₁ : ¬ B.extraSeat J ⟨t,U⟩) (h₂ : ¬B.extraSeat J ⟨t,W⟩)
    (hs : B.sent (finalMask g P F T J))
    (hd : word g U (B.firstName (finalMask g P F T J)) ≠ 0) :
    word g U ∈ a.designated B.v J := by
  have hU := (mem_filter.mp hu).1
  have hW := (mem_filter.mp hw).1
  have h₃ := oneAt a.clock ht hp hU
  have h₄ := oneAt a.clock ht hp hW
  have ha := (mem_filter.mp hU).1
  have hb := (mem_filter.mp hW).1
  have hu' : word g U ∈ lastPool g P F T J := pool_mem.mpr ⟨h₃,t,ht,U,ha,rfl,hc⟩
  have hw' : word g W ∈ lastPool g P F T J := pool_mem.mpr ⟨h₄,t,ht,W,hb,rfl,hc⟩
  have hne : finalMask g P F T J ≠ word g U := by
    intro h
    have hz := add_left_cancel (he.trans (h.trans (add_zero _).symm))
    obtain ⟨d,hd⟩ := user hb
    exact hd (congrFun hz d)
  unfold extraSeat at h₁ h₂
  obtain ⟨h₁,hrest⟩ := not_or.mp h₁
  obtain ⟨hcap,hrest⟩ := not_or.mp hrest
  obtain ⟨hE,hS⟩ := not_or.mp hrest
  have he₁ := true_single (b:=⟨t,U⟩) a (at_book.mpr ⟨ht,ha⟩) (not_not.mp h₁)
  have he₂ := true_single (b:=⟨t,W⟩) a (at_book.mpr ⟨ht,hb⟩)
    (not_not.mp (not_or.mp h₂).1)
  refine pair_test hu' hw' he he₁ he₂ (Or.inl ⟨?_,?_,?_⟩)
  · exact ⟨t,ht,U,ha,W,hb,h₃,h₄,rfl,he⟩
  · exact le_of_not_gt fun h => hS ⟨hu',h⟩
  exact B.sends_to hs hne hd (not_not.mp hE) hcap

theorem eligible_pair (ht : t ∈ T) (hp : privateTime g P F t J)
    (hu : U ∈ goodSites g P F T t J) (hw : W ∈ goodSites g P F T t J)
    (hc : count g P F t J ≤ 4)
    (he : word g U + word g W=finalMask g P F T J)
    (h₁ : ¬ B.extraSeat J ⟨t,U⟩) (h₂ : ¬B.extraSeat J ⟨t,W⟩)
    (hU : 0 < (B.phase J).U) :
    word g U ∈ a.designated B.v J ∧ word g W ∈ a.designated B.v J := by
  have hs := (B.upgrades (.inr hU)).2
  have hd : finalMask g P F T J (B.firstName (finalMask g P F T J)) ≠ 0 :=
    B.law.marks _ ((B.panel.optimal A).1 hs.1) center
  by_cases hz : word g U (B.firstName (finalMask g P F T J)) ≠ 0
  · have h₃ := B.nominee ht hp hu hw hc he h₁ h₂ hs hz
    exact ⟨h₃,selected_pair h₃ he⟩
  have hv : word g W (B.firstName (finalMask g P F T J)) ≠ 0 := by
    intro hv
    apply hd
    exact (congrFun he _).symm.trans (by rw [Pi.add_apply,hv,not_ne_iff.mp hz,add_zero])
  have he' := (add_comm ..).trans he
  have h₃ := B.nominee ht hp hw hu hc he' h₂ h₁ hs hv
  exact ⟨selected_pair h₃ he',h₃⟩

end Brief
end
end R67.Era.Season.Scene
