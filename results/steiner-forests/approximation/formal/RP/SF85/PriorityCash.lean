import RP.SF85.PrioritySplit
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

theorem exact_single (he : a.early (word g U) J) (hn : g.width F (Net.tag U)=1) (t : ℚ) :
    v.splitIncome U t=β*p-t*(p-min p (v.money (word g U))) := by
  simp [splitIncome,show ∃ J,a.early (word g U) J from ⟨_,he⟩,hn]

theorem exact_double (he : a.early (word g U) J) (hn : g.width F (Net.tag U)=2) (t : ℚ) :
    v.splitIncome U t=t*double a J U (v.money (word g U)) := by
  have h0 : ∃ J,a.early (word g U) J := ⟨_,he⟩
  have heq : h0.choose=J := singleton_inj.mp (h0.choose_spec.1.symm.trans he.1)
  simp [splitIncome,h0,heq,hn]

theorem exact_deferral (hm : awaiting a U) (t : ℚ) :
    v.splitIncome U t=β*p := by
  have h0 : ¬ ∃ J,a.early (word g U) J := by
    rintro ⟨J,hJ⟩
    have := hm.1
    rw [hJ.1,card_singleton] at this
    omega
  rw [splitIncome,dite_eq_right h0,ite_eq_left hm]

theorem double_bound (hi : word g U ∈ g.labels P h) (J : Finset V) :
    0 ≤ double a J U (v.money (word g U)) ∧ double a J U (v.money (word g U)) ≤ 1 := by
  obtain ⟨h1,h2⟩ := v.limited hi
  have h₀ := h2.trans (show R85.J ≤ 1 by norm_num [R85.J])
  unfold double
  split
  · exact ⟨h1,h₀⟩
  exact ⟨le_min p_pos.le h1,(min_le_right ..).trans h₀⟩

theorem income_bounds (hi : word g U ∈ g.labels P h)
    (hx : 0 ≤ t) (ht : t ≤ β) :
    0 ≤ v.splitIncome U t ∧ v.splitIncome U t ≤ β := by
  have hp : p ≤ 1 := by norm_num [p]
  have hq := mul_nonneg β_pos.le p_pos.le
  have h' := mul_le_of_le_one_right β_pos.le hp
  unfold splitIncome
  split
  next he =>
    split
    · have h₀ := sub_nonneg.mpr (min_le_left p (v.money (word g U)))
      exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
         (sub_le_self p (le_min p_pos.le (v.limited hi).1)) hx).trans
         (mul_le_mul_of_nonneg_right ht p_pos.le)),
         (sub_le_self _ (mul_nonneg hx h₀)).trans h'⟩
    split
    · obtain ⟨h₁,h₂⟩ := v.double_bound hi he.choose
      exact ⟨mul_nonneg hx h₁,(mul_le_of_le_one_right hx h₂).trans ht⟩
    exact ⟨le_rfl,β_pos.le⟩
  split
  · exact ⟨hq,h'⟩
  exact ⟨le_rfl,β_pos.le⟩

theorem cover_piece (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (S : Finset (Mask D)) (hs : S ⊆ v.qualified) :
    v.splitIncome U (if word g U ∈ S then β else 0) ≤
    β*((v.short S).proceeds v.full r U + a.contactFee r U) := by
  have h₀ := (v.short S).nonnegative v.full hr hu
  by_cases hpt : a.latePoint r U
  · have he := (v.income_bounds (appears_public a.clock hr hu)
      (t:=if word g U ∈ S then β else 0) (by split <;> first | exact β_pos.le | exact le_rfl)
      (by split <;> first | exact β_pos.le | exact le_rfl)).2
    apply he.trans
    rw [contactFee,ite_eq_left hpt]
    exact le_mul_of_one_le_right β_pos.le (le_add_of_nonneg_left h₀)
  rw [contactFee,ite_eq_right hpt,add_zero]
  have hn := mul_nonneg β_pos.le h₀
  have hmem : word g U ∈ v.qualified ∩ S ↔ word g U ∈ S :=
    ⟨fun h => (mem_inter.mp h).2,fun h => mem_inter.mpr ⟨hs h,h⟩⟩
  by_cases he : ∃ J,a.early (word g U) J
  · obtain ⟨J,he⟩ := he
    by_cases h1 : g.width F (Net.tag U)=1
    · rw [v.exact_single he h1]
      have hq := v.b_one hr hu hpt he h1 S
      simp only [hmem] at hq
      apply le_trans _ (mul_le_mul_of_nonneg_left hq β_pos.le)
      split <;> exact le_of_eq (by ring)
    by_cases h2 : g.width F (Net.tag U)=2
    · rw [v.exact_double he h2]
      have hq := v.b_two hr hu hpt he h2 S
      simp only [hmem] at hq
      apply le_trans _ (mul_le_mul_of_nonneg_left hq β_pos.le)
      split <;> exact le_of_eq (by ring)
    simpa only [splitIncome,dite_eq_left (show ∃ J,a.early (word g U) J from ⟨J,he⟩),
      ite_eq_right h1,ite_eq_right h2] using hn
  by_cases hm : awaiting a U
  · rw [v.exact_deferral hm]
    exact mul_le_mul_of_nonneg_left
      (deferred (p₀:=v.short S) (c:=v.full) (fun _ h => h.elim) hr hu hpt hm (.inr rfl)) β_pos.le
  rw [splitIncome,dite_eq_right he,ite_eq_right hm]
  exact hn

theorem use_one_selection :
    ∃ S, sumOver g T (fun _ U => v.reserve U) ≤
      β*(sumOver g T ((v.short S).proceeds v.full)+2*tiny*g.bill F) := by
  obtain ⟨S,hs,ht⟩ := v.available_set
  have hh := ht.trans (sums (fun r hr U hu => v.cover_piece hr hu S hs))
  rw [total_mul,total_add] at hh
  exact ⟨S,hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl a.total_contacts) β_pos.le)⟩
end Board
end Scene
end Season
end Era
end
end R85
