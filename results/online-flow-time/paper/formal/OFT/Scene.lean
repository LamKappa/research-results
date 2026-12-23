module

public import OFT.Round

/-! Simulate a single round in an arbitrary background, keeping
the same finite label set and the same deterministic agent. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset Role
open scoped Classical

structure Scene (ι : Type) extends Zoom where
  key : Role ↪ ι
  rest : Data ι

def Offer.unit (t : ℝ) (h : NatTime t) : Offer :=
  ⟨t,1,2,false,h,NatTime.one,⟨2,by norm_num⟩,by norm_num,by norm_num,by norm_num⟩

def initial : Data Role
  | X => ⟨0,95,235,true,NatTime.zero,⟨95,by norm_num⟩,⟨235,by norm_num⟩,by norm_num,by norm_num,by norm_num⟩
  | Y => ⟨0,100,180,true,NatTime.zero,⟨100,by norm_num⟩,⟨180,by norm_num⟩,by norm_num,by norm_num,by norm_num⟩
  | Z => Offer.unit 400 ⟨400,by norm_num⟩

namespace Scene
variable {ι : Type} (F : Scene ι)

def patch (q : Data Role) (j : ι) :=
  if h : ∃ i, F.key i = j then F.zoom (q h.choose) else F.rest j

@[simp] theorem at_key (q : Data Role) (i : Role) : F.patch q (F.key i) = F.zoom (q i) := by
  have h : ∃ k, F.key k = F.key i := ⟨_,rfl⟩
  rw [patch,dite_eq_left h,F.key.injective h.choose_spec]

theorem off_key (q : Data Role) {j : ι} (h : ∀ i, F.key i ≠ j) :
    F.patch q j = F.rest j := by
  exact dite_eq_right (not_exists.mpr h)

variable [Fintype ι] (P : Agent ι)

def served (q : Data Role) (i : Role) (t : ℝ) :=
  (P.run (F.patch q)).y (F.key i) (F.time t) / F.s

theorem nn (q : Data Role) (i : Role) (t : ℝ) : 0 ≤ F.served P q i t :=
  div_nonneg ((P.good _).nn _ _) F.pos.le

theorem mono (q : Data Role) (i : Role) : Monotone (F.served P q i) :=
  fun _ _ h => div_le_div_of_nonneg_right ((P.good _).mono _ (F.toZoom.mono h)) F.pos.le

theorem speed (q : Data Role) (i : Role) (a b : ℝ) (h : a ≤ b) :
    F.served P q i b - F.served P q i a ≤ b-a := by
  rw [served,served,←sub_div,div_le_iff₀ F.pos]
  have he := (P.good (F.patch q)).speed (F.key i) (F.toZoom.mono h)
  unfold Zoom.time at *
  linarith

theorem cap (q : Data Role) {a b : ℝ} (h : a ≤ b) :
    (F.served P q X b - F.served P q X a) +
    (F.served P q Y b - F.served P q Y a) +
    (F.served P q Z b - F.served P q Z a) ≤ b-a := by
  have he := (P.good (F.patch q)).cap (F.toZoom.mono h) (univ.map F.key)
  rw [sum_map,role_sum] at he
  unfold served
  rw [←sub_div,←sub_div,←sub_div,←add_div,←add_div,div_le_iff₀ F.pos]
  unfold Zoom.time at *
  linarith

theorem start (q : Data Role) (i : Role) {t : ℝ} (h : t ≤ (q i).r) :
    F.served P q i t = 0 := by
  have he : F.time t ≤ release (F.patch q) (F.key i) := by
    rw [release,F.at_key]
    exact F.toZoom.mono h
  rw [served,(P.good _).start _ _ he,zero_div]

/-- A local indistinguishability check transports all service values
through the specified cutoff. Values here are in normalized units. -/
theorem replay {D E : Data Role} {t : ℝ}
    (h : ∀ i, ((D i).same (E i) ∧
      ((D i).p = (E i).p ∨ F.served P D i t < (D i).p ∧ F.served P D i t < (E i).p)) ∨
       (t ≤ (D i).r ∧ t ≤ (E i).r)) (j : Role) :
    F.served P D j t = F.served P E j t := by
  have pub : Public (F.patch D) (F.patch E) (F.time t) := by
    intro i
    by_cases e : ∃ k, F.key k = i
    · obtain ⟨k,rfl⟩ := e
      rw [F.at_key,F.at_key]
      rcases h k with ⟨⟨hr,ha,hb⟩,_⟩|⟨hr,hr'⟩
      · left;unfold Offer.same Zoom.zoom;dsimp
        rw [hr,ha,hb];simp
      · exact Or.inr ⟨F.toZoom.mono hr,F.toZoom.mono hr'⟩
    · rw [F.off_key D (not_exists.mp e),F.off_key E (not_exists.mp e)]
      exact Or.inl ⟨rfl,rfl,rfl⟩
  have he := P.online _ _ _ pub
  have hs := unchanged (P.good _) (P.good _) he
  have ee : ∀ i, (P.run (F.patch D)).y i (F.time t) = (P.run (F.patch E)).y i (F.time t) := by
    apply hs
    intro i hi
    by_cases e : ∃ k, F.key k = i
    · obtain ⟨k,rfl⟩ := e
      rw [size,size,F.at_key,F.at_key,Zoom.zoom_size,Zoom.zoom_size] at hi ⊢
      rcases h k with ⟨_,hh|⟨h1,h2⟩⟩|⟨h1,h2⟩
      · exact False.elim (hi (congrArg (F.s * ·) hh))
      · exact ⟨(div_lt_iff₀' F.pos).mp h1,(div_lt_iff₀' F.pos).mp h2⟩
      · have hh := F.start P D k h1
        exact ⟨(div_lt_iff₀' F.pos).mp (hh.trans_lt (D k).pn),
          (div_lt_iff₀' F.pos).mp (hh.trans_lt (E k).pn)⟩
    · exact False.elim (hi (congrArg Offer.p ((F.off_key D (not_exists.mp e)).trans
        (F.off_key E (not_exists.mp e)).symm)))
  exact congrArg (· / F.s) (ee _)

end Scene
end OFT.Pair
