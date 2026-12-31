import DD.Weave.Wallet
import DD.Weave.Clip
import DD.Weave.Twice

namespace DD.Weave
open Price KSum Twig Tile Tile.Kind Budget Early
noncomputable section

def cutKind (r : Role) : Bool := r.wide || r.mid
def directFee (r : Role) (x w v : ℝ) (ch : Bool) :=
  if ch && !cutKind r then max (ordinary x w) (min x v) else ordinary x w
def highFee (x w v : ℝ) (ch : Bool) :=
  if ch then max (ordinary x w) (min x v) else ordinary x w
def dues (r : Role) (x w v d : ℝ) (ch : Bool) :=
  (if r.hi then e*min ((13/20)*d) (highFee x w v ch) else 0) +
  (if r.relay then (e + (if ch then e₃ else 0)) * r.share * directFee r x w v ch else 0)
def allotted (a : Job) (b : Geo) :=
  (if a.hi then e*min ((13/20)*b.r) (a.cashed b) else 0) +
  (if a.relay then (e + (if a.j == C then e₃ else 0)) * a.share*a.second b else 0)

theorem bits (r : Role) (ch : Bool) :
    (ch && !cutKind r) = (ch && !r.wide && !r.mid) := by
  simp [cutKind,Bool.and_assoc]

theorem recalibrate (a : Job) (b : Geo) (ch : Bool) (c : (a.j == C)=ch) :
    allotted a b = dues a.toRole b.x b.W b.v b.r ch := by
  rw [allotted,dues,Job.cashed,Job.second,c,directFee,highFee,bits]
  rfl

theorem decrease {x w y δ : ℝ} (d0 : 0 ≤ δ) (dy : y ≤ w+δ) :
    ordinary x w ≤ ordinary x y + δ := by
  rw [ordinary,ordinary,←max_add_add_right]
  exact max_le_max (by linarith) (by linarith)

theorem high_drop {x w y d v : ℝ} (d0 : 0 ≤ d) (dy : y ≤ w+d) (ch : Bool) :
    highFee x w v ch ≤ highFee x y v ch + d := by
  rw [highFee,highFee];split
  · rw [←max_add_add_right];exact max_le_max (decrease d0 dy) (le_add_of_nonneg_right d0)
  · exact decrease d0 dy

theorem fork_drop {x w y d v : ℝ} (d0 : 0 ≤ d) (dy : y ≤ w+d) (r : Role) (ch : Bool) :
    directFee r x w v ch ≤ directFee r x y v ch + d :=
  high_drop d0 dy (ch && !cutKind r)

theorem stale (r : Role) (ch : Bool) {x w y d v s : ℝ}
    (d0 : 0 ≤ d) (dy : y ≤ w+d) (p : ¬ (r.hi ∧ r.relay)) :
    dues r x w v s ch ≤ dues r x y v s ch + (e+e₃)*d := by
  have q := fork_drop (x:=x) (v:=v) d0 dy r ch
  have u : min (13/20*s) (highFee x w v ch) ≤ min (13/20*s) (highFee x y v ch)+d := by
    rw [←min_add_add_right];exact min_le_min (le_add_of_nonneg_right d0) (high_drop d0 dy ch)
  have nn := mul_nonneg e₃_pos.le d0
  have ff := mul_nonneg e_pos.le d0
  have l : (0:ℝ) ≤ r.share ∧ (r.share:ℝ) ≤ 1 := by unfold Role.share;split <;> norm_num
  have v1 : (if ch then e₃ else 0) ≤ e₃ := by split;exact le_rfl;exact e₃_pos.le
  have v0 : 0 ≤ if ch then e₃ else 0 := by split;exact e₃_pos.le;exact le_rfl
  have lo := mul_nonneg (add_nonneg e_pos.le v0) l.1
  have up := mul_le_mul (add_le_add_right v1 e) l.2 l.1 (add_nonneg e_pos.le e₃_pos.le)
  rw [dues,dues]
  split
  · rename_i a
    have g : ¬r.relay := fun q => p ⟨a,q⟩
    rw [ite_eq_right g,ite_eq_right g]
    linarith only [mul_le_mul_of_nonneg_left u e_pos.le,nn]
  · split
    · linarith only [mul_le_mul_of_nonneg_left q lo,mul_le_mul_of_nonneg_right up d0]
    · linarith only [nn,ff]
end
end DD.Weave
