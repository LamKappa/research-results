import DD.Tile.Detect
/-!
Soundness of compact Farkas certificates with guarded disjunctions. A row
is ignored unless explicitly available on this path. A split can authorize
a set of inequalities only via the semantic coverage condition Sheet.Fits.
-/
namespace DD.Tile
open Packed

structure Sheet where
  row : ℕ → Packed
  head : Packed
  initial : ℕ
  count : ℕ → ℕ
  mark : ℕ → ℕ → ℕ

def Credit (x : ℕ → ℝ) (w : Packed) : Prop := ∃ b : ℝ, w.Holds x b ∧ 0 ≤ b

def Enabled (s : Sheet) (x : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ i, m.testBit i → Credit x (s.row i)

structure Sheet.Fits (s : Sheet) (x : ℕ → ℝ) (t : ℝ) : Prop where
  hx : Orthant x
  target : s.head.Holds x t
  facts : Enabled s x s.initial
  cover : ∀ j, ∃ k < s.count j, Enabled s x (s.mark j k)

def widthC : ℕ := 2 ^ 232

def collect (s : Sheet) (mask : ℕ) : ℕ → ℕ → Packed
  | 0,_ => zero
  | n+1,w =>
    if w == 0 then zero else
    let i := w % 2048
    let f := collect s mask n (w / (2048 * widthC))
    if mask.testBit i then join (scale (w / 2048 % widthC) (s.row i)) f else f

def submits (s : Sheet) (m factor v : ℕ) :=
  (factor != 0) && ((s.head.scale factor).join (collect s m 48 v).flip).check

inductive Chart
  | done (factor code : ℕ)
  | split (j : ℕ) (a b c d : Chart)

def valid (s : Sheet) (m : ℕ) : Chart → Bool
  | .done n code => submits s m n code
  | .split j a b c d =>
    (s.count j ≤ 4) && valid s (m ||| s.mark j 0) a &&
      valid s (m ||| s.mark j 1) b &&
      ((s.count j ≤ 2) || valid s (m ||| s.mark j 2) c) &&
      ((s.count j ≤ 3) || valid s (m ||| s.mark j 3) d)

variable {x : ℕ → ℝ} {s : Sheet} {m n : ℕ} {t : ℝ}

theorem Credit.zero (x : ℕ → ℝ) : Credit x Packed.zero := ⟨0,Holds.zero x,le_refl _⟩

theorem Credit.join {a b : Packed} (h : Credit x a) (k : Credit x b) :
    Credit x (Packed.join a b) := by
  obtain ⟨p,h,hp⟩ := h
  obtain ⟨q,k,hq⟩ := k
  exact ⟨_,h.join k,add_nonneg hp hq⟩

theorem Credit.scale {a : Packed} (h : Credit x a) (w : ℕ) : Credit x (Packed.scale w a) := by
  obtain ⟨b,h,hb⟩ := h
  exact ⟨_,h.scale w,mul_nonneg (Nat.cast_nonneg _) hb⟩

theorem Enabled.combine (h : Enabled s x m) (k : Enabled s x n) :
    Enabled s x (m ||| n) := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (h i) (k i)

theorem Enabled.collect (h : Enabled s x m) (l z : ℕ) : Credit x (Tile.collect s m l z) := by
  induction l generalizing z with
  | zero => exact Credit.zero _
  | succ n ih =>
    rw [Tile.collect]
    split
    · exact Credit.zero _
    · dsimp only
      split
      · rename_i him; exact ((h _ him).scale _).join (ih _)
      · exact ih _

theorem Sheet.Fits.step (f : s.Fits x t) (h : Enabled s x m) {z : ℕ}
    (ok : submits s m n z) : 0 ≤ t := by
  simp only [submits,Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨a,ha,nn⟩ := h.collect 48 z
  have C := ((f.target.scale n).join ha.flip).sound f.hx ok.2
  have pos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero ok.1
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (n:ℝ)*t) pos

theorem Sheet.Fits.sound (f : s.Fits x t) (h : Enabled s x m) (p : Chart)
    (ok : valid s m p) : 0 ≤ t := by
  induction p generalizing m with
  | done factor z => exact f.step h (n:=factor) (z:=z) ok
  | split j a b c d ia ib ic id =>
    simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨size,va⟩,vb⟩,vc⟩,vd⟩ := ok
    obtain ⟨i,hi,enabled⟩ := f.cover j
    have h' := h.combine enabled
    have co : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases co with rfl|rfl|rfl|rfl
    · exact ia h' va
    · exact ib h' vb
    · exact ic h' (vc.resolve_left (by omega))
    · exact id h' (vd.resolve_left (by omega))

def Submitted (s : Sheet) := ∃ c : Chart, valid s s.initial c = true

theorem Submitted.sound (h : Submitted s) (f : s.Fits x t) : 0 ≤ t := by
  obtain ⟨p,z⟩ := h
  exact f.sound f.facts p z
end DD.Tile
