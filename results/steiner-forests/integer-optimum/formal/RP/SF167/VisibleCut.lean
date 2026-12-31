import RP.SF167.TagSources
namespace R67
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

namespace Docket
variable (a : Docket g P F h Y T)
open Parcel
variable [DecidableEq D] {c : Finset (Mask D)} {H : Finset E}

open Convey

def radius (_ : Unit := ()) : ℚ := 8*Sweep.inv/ε
def window (_ : Unit := ()) : ℚ := 2*radius+2*Sweep.reach
theorem radius_pos : 0 < radius := by
  have hi : 0 < (Sweep.inv:ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have he := eps_pos
  unfold radius;positivity
theorem wide : 0 < window := by
  unfold window
  have := radius_pos
  positivity
theorem inside_window : radius ≤ window := by
  rw [window]
  linarith only [radius_pos,Nat.cast_nonneg (α:=ℚ) Sweep.reach]
theorem units_time : (ε/8)*radius=Sweep.inv := by
  have he := eps_pos
  unfold radius
  field_simp

def touched (J : Finset V) (i : Mask D) (e : E) :=
  e ∈ tree g P F J ∧ ∃ x y,a.admitsSide i x ∧ g.edgeEnd e y ∧
    (prepaid g P).within x y (window*g.publicTime P h i)

def chip (J : Finset V) (i : Mask D) (e : E) :=
  if a.touched J i e then min (g.cost e) (window*g.publicTime P h i) else 0

def quota (c : Finset (Mask D)) (J : Finset V) (i : Mask D) (e : E) :=
  (if g.cost e ≤ a.chip J i e then a.receipt c J e else 0) + ε*a.chip J i e

def clipped (J : Finset V) (I : Finset (Mask D)) (e : E) := top (a.chip J) I e
def inner (J : Finset V) (I : Finset (Mask D)) :=
  (tree g P F J).filter fun e => g.cost e≤a.clipped J I e

omit [DecidableEq D] in
theorem chip_bounds (J : Finset V) (i : Mask D) (e : E) :
    0 ≤ a.chip J i e ∧ a.chip J i e ≤ g.cost e ∧
      a.chip J i e ≤ window*g.publicTime P h i := by
  have h₁ := g.nn e
  have h₂ := mul_nonneg wide.le (g.public_nn P h i)
  unfold chip
  split
  · exact ⟨le_min h₁ h₂,min_le_left ..,min_le_right ..⟩
  · exact ⟨le_rfl,h₁,h₂⟩

theorem quota_bounds (c : Finset (Mask D)) (J : Finset V) (i : Mask D) (e : E) :
    0 ≤ a.quota c J i e ∧
     a.quota c J i e ≤ a.receipt c J e+ε*g.cost e ∧
     a.quota c J i e ≤ (p+ε)*a.chip J i e := by
  obtain ⟨hn,hl,_⟩ := a.chip_bounds J i e
  obtain ⟨h1,h2⟩ := a.affordable c J e
  have hv := mul_le_mul_of_nonneg_left hl eps_pos.le
  have hz := mul_nonneg eps_pos.le hn
  rw [quota]
  split
  next hh =>
    exact ⟨add_nonneg h1 hz,by linarith only [hv],by
      linarith only [h2,mul_le_mul_of_nonneg_left hh p_pos.le]⟩
  next => exact ⟨add_nonneg le_rfl hz,by linarith only [hv,h1],
    by linarith only [mul_nonneg p_pos.le hn]⟩

omit [DecidableEq D] in
theorem visible_length (J : Finset V) (hi : i ∈ I) (ht : a.touched J i e₁)
    (he : e₁ ∈ tree g P F J) (hf : e₁ ∉ a.inner J I) :
    window*g.publicTime P h i ≤ a.clipped J I e₁ := by
  have ha : a.clipped J I e₁ < g.cost e₁ :=
    lt_of_not_ge fun h' => hf (mem_filter.mpr ⟨he,h'⟩)
  have hx : a.chip J i e₁ ≤ a.clipped J I e₁ := dominates hi
  rw [chip,ite_eq_left ht] at hx
  exact (min_le_iff.mp hx).resolve_left ha.not_ge

omit [DecidableEq D] in
theorem clipped_nn (J : Finset V) (I : Finset (Mask D)) (e : E) :
    0 ≤ a.clipped J I e := Convey.positive ..

omit [DecidableEq D] in
theorem clipped_le (J : Finset V) (I : Finset (Mask D)) (e : E) :
    a.clipped J I e ≤ g.cost e :=
  Convey.maximum (g.nn e) (fun i _ => (a.chip_bounds J i e).2.1)

omit [DecidableEq D] in
theorem solid (he : e₁ ∈ a.inner J I) :
    a.clipped J I e₁ = g.cost e₁ :=
  le_antisymm (a.clipped_le ..) (mem_filter.mp he).2

theorem under_peak (c : Finset (Mask D)) (J : Finset V) (I : Finset (Mask D)) (e : E) :
    (if e ∈ a.inner J I then a.receipt c J e else 0)+ε*a.clipped J I e ≤
      top (a.quota c J) I e := by
  rcases (a.clipped_nn J I e).eq_or_lt with he|hp
  · have h0 : (if e ∈ a.inner J I then a.receipt c J e else 0) ≤ 0 := by
      split
      next h =>
        apply (a.affordable c J e).2.trans
        rw [←a.solid h,←he,mul_zero]
      next => exact le_rfl
    rw [←he,mul_zero,add_zero]
    exact h0.trans (Convey.positive ..)
  obtain ⟨i,hi,he⟩ := attained (f:=fun i => a.chip J i e) hp
  change a.chip J i e=a.clipped J I e at he
  apply le_trans _ (dominates (f:=fun i => a.quota c J i e) hi)
  rw [quota,he]
  apply add_le_add_left
  split
  next h => rw [ite_eq_left (mem_filter.mp h).2]
  next => split;exact (a.affordable ..).1;exact le_rfl

theorem all_peaks (c : Finset (Mask D)) (J : Finset V) (I : Finset (Mask D)) :
    (∑ e ∈ a.inner J I,a.receipt c J e)+
      ε*(∑ e ∈ tree g P F J,a.clipped J I e) ≤
    ∑ e ∈ tree g P F J,top (a.quota c J) I e := by
  have hv := sum_le_sum (s:=tree g P F J) fun e _ => a.under_peak c J I e
  have he : (tree g P F J).filter (fun e => e ∈ a.inner J I)=a.inner J I := by
    ext e
    exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp h).1)
  rwa [sum_add_distrib,←mul_sum,←sum_filter,he] at hv
end Docket
end Era
end
end R67
