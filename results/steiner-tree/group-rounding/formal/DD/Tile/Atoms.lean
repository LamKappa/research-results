import DD.Tile.Dial
import DD.Tile.Cards

namespace DD.Tile
open Page Term Finset

def tally (f : ℕ → Term) : ℕ → Term
  | 0 => 0
  | k+1 => tally f k + f k

theorem eval_tally (x : ℕ → ℝ) (f : ℕ → Term) (n : ℕ) :
    (tally f n).eval x = ∑ i ∈ range n, (f i).eval x := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ev_add,ih,sum_range_succ]

structure Pane where
  band : ℕ
  start : ℕ

namespace Pane
def mult (p : Pane) (f : Node → ℚ) : Term :=
  tally (fun i => f (node (mesh p.band) i) • atom (p.start+i)) (mesh p.band).length
def signTest (p : Pane) (c : Line) : Page :=
  either (two (-(p.mult (fun v => if 0 < c.test v then 1 else 0)))
    (-(p.mult (fun v => if c.test v < 0 then 1 else 0))))

def claims (p : Pane) (t r q : Term) : Page :=
  both (p.mult (fun _ => 1) - t) ++ both (p.mult Prod.fst - r) ++
  both (p.mult Prod.snd - q) ++ all ((grid p.band).map p.signTest)

def fare (p : Pane) (k : ℕ) : Term :=
  p.mult (meshPrice k) + if p.band < 6 then p.mult (turnQ p.band) else 0

noncomputable def cells (p : Pane) (x : ℕ → ℝ) (i : ℕ) := if i < (mesh p.band).length then x ((p.start+i)%ncell) else 0
def Stamped (p : Pane) (x : ℕ → ℝ) (t r q : ℝ) :=
  Weights p.band t r q (p.cells x)

variable {p : Pane} {t r q : ℝ} {x : ℕ → ℝ}

theorem eval_mult (p : Pane) (x : ℕ → ℝ) (f : Node → ℚ) :
    (p.mult f).eval x = score p.band (p.cells x) f := by
  rw [mult,eval_tally,score]
  exact sum_congr rfl fun i hi => by rw [ev_scale,ev_atom,mul_comm,cells,ite_eq_left (mem_range.mp hi)]

theorem Stamped.sign (h : p.Stamped x t r q) {c : Line} (hc : c ∈ grid p.band) :
    (p.signTest c).Live x := by
  simp only [signTest,two_simple,ev_neg,eval_mult]
  rcases Weights.sign h c hc with ht|ht
  · left
    suffices score p.band (p.cells x) (fun v => if 0 < c.test v then 1 else 0) = 0 by
      rw [this,neg_zero]
    unfold score;apply sum_eq_zero;intro i hi;dsimp only;split
    · rename_i e; rw [ht i (mem_range.mp hi) e,zero_mul]
    · simp
  · right
    suffices score p.band (p.cells x) (fun v => if c.test v < 0 then 1 else 0) = 0 by
      rw [this,neg_zero]
    unfold score;apply sum_eq_zero;intro i hi;dsimp only;split
    · rename_i e; rw [ht i (mem_range.mp hi) e,zero_mul]
    · simp

theorem Stamped.live {a b c : Term} (h : p.Stamped x (a.eval x) (b.eval x) (c.eval x)) :
    (p.claims a b c).Live x := by
  simp only [claims,join_live,both_live,ev_sub,eval_mult,sub_eq_zero,all_live]
  refine ⟨⟨⟨Lanes.mass h,Lanes.rise h⟩,Lanes.gap h⟩,?_⟩
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact h.sign hu

theorem Stamped.pay (h : p.Stamped x t r q) (k : ℕ) :
    (p.mult (meshPrice k)).eval x = price k t r := by
  rw [eval_mult]
  exact Weights.price h k

theorem Stamped.quote (h : p.Stamped x t r q) (k : ℕ) :
    (p.fare k).eval x = price k t r + if p.band < 6 then turn p.band t r q else 0 := by
  rw [fare,ev_add,h.pay]
  split
  · rename_i lt
    rw [eval_mult]
    exact congrArg (price k t r + ·) (Weights.turn h lt)
  · rfl

theorem Stamped.abs {f : Node → ℚ} {z : ℝ} (h : p.Stamped x t r q)
    (exactSum : Lanes p.band (p.cells x) f z) :
    |z| ≤ (p.mult (fun n => |f n|)).eval x := by
  rw [eval_mult,← show score _ _ _ = z from exactSum]
  unfold score
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (h.nn i),Rat.cast_abs]

end Pane
end DD.Tile
