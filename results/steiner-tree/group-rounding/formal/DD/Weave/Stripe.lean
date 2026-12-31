import DD.Tile.Bridge
import DD.Weave.Phase
import DD.Late.Arm
/-! The tag is determined by the fixed threshold and the actual shape.
The two band selectors cover closed endpoints and zero-length branches. -/
namespace DD.Weave
open Clock Price Finset Budget KSum Twig Tile
noncomputable section
open Kind

def index (z v : ℝ) : ℕ :=
  if 4*z ≤ v then 0 else if 2*z ≤ v then 1 else if 5*z ≤ 4*v then 2 else 3

theorem below (z v : ℝ) (z0 : 0 ≤ z) (v0 : 0 ≤ v) :
    let d := index z v
    d < 4 ∧ (Job.loEdge d:ℝ)*v ≤ min z v ∧ min z v ≤ (Job.loEdge (d+1):ℝ)*v ∧
    (d ≠ 3 → z ≤ (Job.loEdge (d+1):ℝ)*v) := by
  dsimp only [index]
  split_ifs <;> simp only [Job.loEdge] <;>
    norm_num [min_def] <;> split_ifs <;> norm_num <;> (try constructor) <;> linarith

def pick (q t : ℝ) : ℕ :=
  if 4*q ≤ t then 0 else if 8*q ≤ 3*t then 1 else if 2*q ≤ t then 2 else
    if 50*q ≤ 29*t then 3 else if 25*q ≤ 16*t then 4 else 5

theorem within {q t : ℝ} (q0 : 0 ≤ q) (limit : 10*q ≤ 7*t) :
    let d := pick q t
    d < 6 ∧ (Tile.low d:ℝ)*t ≤ q ∧ q ≤ (roof d:ℝ)*t := by
  dsimp only [pick]
  split_ifs <;> norm_num [Tile.low,roof,aperture] <;> constructor <;> linarith

variable {V ι : Type} [DecidableEq V]
def tag (A : World V ι) (ξ : ℝ) (t : BTree V) : Kind :=
  if Late.inner t then if Late.cherry t then C else if ξ ≤ A.slice t then N else Z
  else T

variable {A : World V ι} {ξ : ℝ} {t i : BTree V}

theorem tag_tip (A : World V ι) (ξ : ℝ) (i : V) : tag A ξ (.tip i) = T := rfl

theorem is_cherry (c : Late.cherry t) (A : World V ι) (ξ : ℝ) : tag A ξ t = C := by
  rw [tag,ite_eq_left ((Late.inner_iff _).mpr (Late.cherry_inner c)),ite_eq_left c]

theorem tag_inner (A : World V ι) (ξ : ℝ) (m : Inner t) : tag A ξ t ≠ T := by
  rw [tag,ite_eq_left ((Late.inner_iff _).mpr m)];split_ifs <;> simp

theorem major_tag (A : World V ι) (ξ : ℝ) (m : Inner t) (notC : ¬Late.cherry t) :
    tag A ξ t = if ξ ≤ A.slice t then N else Z := by
  rw [tag,ite_eq_left ((Late.inner_iff _).mpr m),ite_eq_right notC]

theorem child_below (h : A.Region i) (sub : labels i ⊆ labels t) (l : ξ ≤ A.slice t) :
    tag A ξ i ≠ Z := by
  rw [tag]
  simp only [ite_eq_left (l.trans (h.sliceOrder sub))];split_ifs <;> simp

theorem inner_mass (h : A.Region t) (m : Inner t) (p : InBand ξ) :
    mass A t ξ = (if tag A ξ t = Z then massLow (A.rate t) else Price.δ) + A.extra t := by
  by_cases z : ξ ≤ A.slice t
  · rw [high_case m z,ite_eq_right (child_below h (Subset.refl _) z)]
  have e : ¬Late.cherry t := fun c => z (p.2.trans_eq (Late.cherry_rates h c).2.1.symm)
  rw [major_tag A ξ m e,ite_eq_right z,ite_eq_left rfl,mass,ite_eq_left ((Late.inner_iff _).mpr m),
    phase,ite_eq_right z]

theorem high_le (h : A.Region t) (m : Inner t) (p : InBand ξ) :
    mass A t ξ ≤ Imax := by
  rw [inner_mass h m p]
  have d := h.late_max m
  have k : Δ (A.rate t) ≤ Imax-δ := max_le (sub_nonneg.mpr Price.late.2.2.2.2.1.le)
    (sub_le_sub_right d _)
  change _ + Δ (A.rate t) ≤ _
  split
  · have z : massLow (A.rate t) ≤ δ := (min_le_right ..).trans δ_ge
    linarith
  · linarith
end
end DD.Weave
