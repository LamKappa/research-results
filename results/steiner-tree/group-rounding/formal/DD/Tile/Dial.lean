import DD.Tile.Slice
import DD.Tile.Data
namespace DD.Tile
noncomputable section
open Finset

def score (j : ℕ) (w : ℕ → ℝ) (a : Node → ℚ) :=
  ∑ i ∈ range (mesh j).length, w i * ((a (node (mesh j) i)):ℝ)

def Lanes (j : ℕ) (w : ℕ → ℝ) (a : Node → ℚ) (u : ℝ) := score j w a = u

namespace Lanes
variable {j : ℕ} {w : ℕ → ℝ} {t r q : ℝ}
variable {a b : Node → ℚ} {s v : ℝ}

theorem add (h : Lanes j w a s) (k : Lanes j w b v) :
    Lanes j w (fun x => a x + b x) (s+v) := by
  unfold Lanes at *
  rw [←h,←k]
  simp only [score,Rat.cast_add,mul_add,sum_add_distrib]

theorem sub (h : Lanes j w a s) (k : Lanes j w b v) :
    Lanes j w (fun x => a x - b x) (s-v) := by
  unfold Lanes at *
  rw [←h,←k]
  simp only [score,Rat.cast_sub,mul_sub,sum_sub_distrib]

theorem scale (c : ℚ) (h : Lanes j w a s) :
    Lanes j w (fun x => c * a x) (c*s) := by
  unfold Lanes at *
  rw [←h,score,score,mul_sum]
  exact sum_congr rfl fun i _ => by push_cast;ring

theorem mass (h : Weights j t r q w) : Lanes j w (fun _ => 1) t := by
  simpa only [Lanes,score,Rat.cast_one,total] using h.mass

theorem rise (h : Weights j t r q w) : Lanes j w Prod.fst r := h.rise
theorem gap (h : Weights j t r q w) : Lanes j w Prod.snd q := h.gap

theorem bump (h : Weights j t r q w) (i : ℕ) (hi : stopLine i ∈ cuts) :
    Lanes j w (fun x => max 0 ((stopLine i).test x)) (max 0 (6*r-i*t)) := by
  have m : stopLine i ∈ grid j := List.mem_append_left _ (List.mem_append_right _ hi)
  have v := h.abs _ m _ (Or.inl rfl)
  simp only [Lanes,score]
  simpa [total,stopLine,sub_eq_add_neg] using v

theorem angle (h : Weights j t r q w) (hj : j < 6) {c : Line} (hc : c ∈ turns) :
    Lanes j w (fun x => |c.test x|) (|c.a*r+c.b*q+c.c*t|) := by
  have m : c ∈ grid j := List.mem_append_right _ (by rwa [ite_eq_left hj])
  have v := h.abs _ m _ (Or.inr rfl)
  simpa [Lanes,score,total] using v

theorem sum (l : List Line) (F : Line → Node → ℚ) (g : Line → ℝ)
    (h : ∀ i ∈ l, Lanes j w (F i) (g i)) :
    Lanes j w (fun x => (l.map (fun i => F i x)).sum) (l.map g).sum := by
  induction l with
  | nil => simp [Lanes,score]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))
end Lanes

def marginQ (k i : ℕ) := freePrice k (i-1)-2*freePrice k i+freePrice k (i+1)
def rampQ (k i : ℕ) (v : Node) := marginQ k i * max 0 ((stopLine i).test v)
def ramp (k i : ℕ) (t r : ℝ) := marginQ k i * max 0 (6*r-i*t)

def meshPrice (k : ℕ) (v : Node) :=
  freePrice k 0 + (6 * (freePrice k 1 - freePrice k 0)) * v.1 +
  rampQ k 1 v + rampQ k 2 v + rampQ k 3 v + rampQ k 4 v + rampQ k 5 v
def price (k : ℕ) (t r : ℝ) :=
  freePrice k 0 * t + (6 * (freePrice k 1 - freePrice k 0 : ℚ) : ℚ) * r +
  ramp k 1 t r + ramp k 2 t r + ramp k 3 t r + ramp k 4 t r + ramp k 5 t r

theorem Weights.price {j : ℕ} {w : ℕ → ℝ} {t r q : ℝ}
    (h : Weights j t r q w) (k : ℕ) : Lanes j w (meshPrice k) (Tile.price k t r) := by
  have a : Lanes j w (fun _ => freePrice k 0) (freePrice k 0 * t) := by
    simpa only [mul_one] using (Lanes.mass h).scale (freePrice k 0)
  have b := (Lanes.rise h).scale (6 * (freePrice k 1 - freePrice k 0))
  have c (i : ℕ) (hi : stopLine i ∈ cuts) : Lanes j w (rampQ k i) (ramp k i t r) :=
    (Lanes.bump h i hi).scale (marginQ k i)
  exact (((((a.add b).add (c 1 (by simp [cuts]))).add (c 2 (by simp [cuts]))).add
    (c 3 (by simp [cuts]))).add (c 4 (by simp [cuts]))).add (c 5 (by simp [cuts]))

def feeQ (i : ℕ) (c : Line) (v : Node) : ℚ := (hingeQ i/3) * |c.test v|
def fee (i : ℕ) (c : Line) (t r q : ℝ) :=
  (hingeQ i/3:ℚ) * |(c.a:ℝ)*r+c.b*q+c.c*t|
def turnQ (j : ℕ) (v : Node) : ℚ :=
  slopeQ j * (v.2 - low j) +
  feeQ 0 (turnLine 0 1) v + feeQ 1 (turnLine (-1) 1) v + feeQ 2 (turnLine 5 4) v +
  feeQ 3 (turnLine 1 2) v + feeQ 4 (turnLine 5 1) v + feeQ 5 (turnLine 2 1) v
def turn (j : ℕ) (t r q : ℝ) :=
  slopeQ j * (q - low j * t) +
  fee 0 (turnLine 0 1) t r q + fee 1 (turnLine (-1) 1) t r q +
  fee 2 (turnLine 5 4) t r q + fee 3 (turnLine 1 2) t r q +
  fee 4 (turnLine 5 1) t r q + fee 5 (turnLine 2 1) t r q

theorem Weights.turn {j : ℕ} {w : ℕ → ℝ} {t r q : ℝ}
    (h : Weights j t r q w) (hj : j < 6) :
    Lanes j w (turnQ j) (Tile.turn j t r q) := by
  have a : Lanes j w (fun x => slopeQ j * (x.2 - low j)) (slopeQ j * (q - low j * t)) := by
    simpa only [mul_one] using
      ((Lanes.gap h).sub ((Lanes.mass h).scale (low j))).scale (slopeQ j)
  have b (i : ℕ) (c : Line) (hc : c ∈ turns) :
      Lanes j w (feeQ i c) (fee i c t r q) :=
    (Lanes.angle h hj hc).scale (hingeQ i/3)
  exact (((((a.add (b 0 _ (by simp [turns]))).add (b 1 _ (by simp [turns]))).add
    (b 2 _ (by simp [turns]))).add (b 3 _ (by simp [turns]))).add
    (b 4 _ (by simp [turns]))).add (b 5 _ (by simp [turns]))
end
end DD.Tile
