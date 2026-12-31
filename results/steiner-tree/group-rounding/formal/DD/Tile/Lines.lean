import DD.Constants
import KSum.Network
/-!
An elementary chamber lemma in dimension two. A wall on which the point
already lies must remain tight. In each of two opposite directions in
the current face, stop at the first additional tight wall.
-/
namespace DD.Tile
open Finset

structure Line where
  a : ℚ
  b : ℚ
  c : ℚ
deriving DecidableEq

structure Point where
  r : ℝ
  p : ℝ

noncomputable section

namespace Point
def shift (x d : Point) (t : ℝ) : Point := ⟨x.r+t*d.r,x.p+t*d.p⟩
def rev (d : Point) : Point := ⟨-d.r,-d.p⟩
def between (x y : Point) (t : ℝ) := Point.mk (t*x.r+(1-t)*y.r) (t*x.p+(1-t)*y.p)
def Moves (d : Point) := d.r ≠ 0 ∨ d.p ≠ 0

theorem balance (x d : Point) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ between (x.shift d u) (x.shift d.rev v) q = x := by
  have h := add_pos hu hv
  refine ⟨v/(u+v),div_nonneg hv.le h.le,(div_le_one h).mpr (by linarith),?_⟩
  cases x; unfold between shift rev
  congr 1 <;> dsimp only <;> field_simp <;> ring
end Point

namespace Line
def atP (f : Line) (x : Point) : ℝ := f.a*x.r+f.b*x.p+f.c
def slope (f : Line) (d : Point) : ℝ := f.a*d.r+f.b*d.p
def parallel (f : Line) : Point := ⟨f.b,-f.a⟩
def det (f g : Line) : ℚ := f.a*g.b-f.b*g.a

theorem trans (f : Line) (x d : Point) (t : ℝ) :
    f.atP (x.shift d t) = f.atP x + t * f.slope d := by
  dsimp only [atP,slope,Point.shift]; ring

theorem opp (f : Line) (d : Point) : f.slope d.rev = -f.slope d := by
  dsimp only [slope,Point.rev]; ring

theorem par (f g : Line) : g.slope f.parallel = -(f.det g:ℝ) := by
  unfold slope parallel det; push_cast; ring

theorem middle (f : Line) (x y : Point) (t : ℝ) :
    f.atP (x.between y t) = t*f.atP x+(1-t)*f.atP y := by
  dsimp only [atP,Point.between];ring
end Line

def Side (H : Finset Line) (x y : Point) : Prop :=
  ∀ f ∈ H, (0 ≤ f.atP x → 0 ≤ f.atP y) ∧ (f.atP x ≤ 0 → f.atP y ≤ 0)

namespace Side
variable {H : Finset Line} {x y z : Point}
theorem refl (H : Finset Line) (x : Point) : Side H x x :=
  fun _ _ => ⟨id,id⟩
theorem trans (h : Side H x y) (g : Side H y z) : Side H x z := by
  intro f hf
  exact ⟨(g f hf).1 ∘ (h f hf).1,(g f hf).2 ∘ (h f hf).2⟩
theorem zero (h : Side H x y) {f : Line} (hf : f ∈ H) (e : f.atP x = 0) :
    f.atP y = 0 := le_antisymm ((h f hf).2 e.le) ((h f hf).1 e.ge)

theorem hit {d : Point}
    (flat : ∀ f ∈ H, f.atP x = 0 → f.slope d = 0)
    (push : ∃ f ∈ H, f.atP x * f.slope d < 0) :
    ∃ t : ℝ, 0 < t ∧ Side H x (x.shift d t) ∧
      ∃ f ∈ H, f.slope d ≠ 0 ∧ f.atP (x.shift d t) = 0 := by
  let time := fun f : Line => - f.atP x / f.slope d
  let K := H.filter (fun f => f.atP x * f.slope d < 0)
  have ne : K.Nonempty := by
    obtain ⟨f,hf,u⟩ := push; exact ⟨_,mem_filter.mpr ⟨hf,u⟩⟩
  obtain ⟨f,hf,hmin⟩ := K.exists_min_image time ne
  obtain ⟨mem,neg⟩ := mem_filter.mp hf
  have hne : f.slope d ≠ 0 := by intro e; rw [e,mul_zero] at neg;exact lt_irrefl _ neg
  have ht : 0 < time f := by
    unfold time
    rcases mul_neg_iff.mp neg with ⟨a,b⟩ | ⟨a,b⟩
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos a) b
    · exact div_pos (neg_pos.mpr a) b
  refine ⟨time f,ht,?_,f,mem,hne,?_⟩
  · intro g hg
    rw [Line.trans]
    rcases lt_trichotomy (g.atP x) 0 with hx|hx|hx
    · refine ⟨fun a => (hx.not_ge a).elim,fun _ => ?_⟩
      by_cases a : g.slope d ≤ 0
      · exact add_nonpos hx.le (mul_nonpos_of_nonneg_of_nonpos ht.le a)
      · have a' := lt_of_not_ge a
        have h := hmin g (mem_filter.mpr ⟨hg,mul_neg_of_neg_of_pos hx a'⟩)
        have u := (le_div_iff₀ a').mp h
        linarith
    · rw [flat g hg hx,mul_zero,add_zero]
      exact ⟨id,id⟩
    · refine ⟨fun _ => ?_,fun a => (hx.not_ge a).elim⟩
      by_cases a : 0 ≤ g.slope d
      · exact add_nonneg hx.le (mul_nonneg ht.le a)
      · have a' := lt_of_not_ge a
        have h := hmin g (mem_filter.mpr ⟨hg,mul_neg_of_pos_of_neg hx a'⟩)
        have q := (le_div_iff_of_neg a').mp h
        linarith
  · unfold time
    rw [Line.trans,div_mul_cancel₀ _ hne,add_neg_cancel]
end Side
end
end DD.Tile
