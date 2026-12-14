import ST.Toss
/-! Expected credit of a named edge on a preferred path, then on
the union of the four anchored chains of one marked window. -/
namespace ST.Branch
open Local Law KSum
variable {V : Type}
noncomputable section

def fav (f : ℕ → ℝ) (i : ℕ) := (1/2:ℝ)^i * f (i-1)
theorem fav_step (f : ℕ → ℝ) (i : ℕ) (h : 1 ≤ i) :
    fav f (i+1) = (1/2:ℝ) * fav (fun n => f (n+1)) i := by
  simp only [fav,pow_succ,Nat.add_sub_cancel,Nat.sub_add_cancel h]
  ring
theorem fav_one (f : ℕ → ℝ) : fav f 1 = (1/2)*f 0 := by simp [fav]

theorem spine_avg (t : Branch V) (f : ℕ → ℝ) :
    t.toss.avg (fun s => run s.spine f) = t.weight (fav f) := by
  induction t generalizing f with
  | leaf => rfl
  | node v m l a r b il ir =>
    have step (s : Branch V) :
        s.weight (fun i => fav f (i+1)) =
        (1/2:ℝ)*s.weight (fav (fun n => f (n+1))) := by
      rw [←weight_mul]
      exact weight_eq _ (fav_step f)
    rw [avg_toss,weight,step,step,fav_one]
    simp only [spine,run,avg_div,avg_add,avg_const,il,ir]
    ring

def tailPrice (n : ℕ) := (rebate (n+2):ℝ)
def arms (w : Wing) := run w.on tailPrice + run w.off tailPrice
def coef (n : ℕ) := (1/2:ℝ)^(n-2)*(rebate n:ℝ)

theorem arms_avg (t : Branch V) (p : ℝ) :
    t.toss.avg (fun s => arms (s.wing p)) = t.weight (fun i => coef (i+1)) := by
  cases t with
  | leaf => simp [toss,arms,wing,run,weight]
  | node v m l a r b =>
    have e (s : Branch V) : s.weight (fun i => coef (i+1+1)) =
        s.weight (fav (fun n => tailPrice (n+1))) := by
      apply weight_eq
      intro i hi
      rw [coef,fav,tailPrice,show i+1+1-2=i by omega,Nat.sub_add_cancel hi]
    have h : coef 2 = tailPrice 0 := by norm_num [coef,tailPrice]
    rw [avg_toss,weight,e,e,h]
    simp only [arms,wing,run,avg_div,avg_add,avg_const,spine_avg]
    ring

def headCredit (w : Wing) := (rebate 1:ℝ) * w.price + arms w

theorem credit_eq (w : Fan) :
    value w.rows rebateForm = headCredit w.left + headCredit w.right := by
  rw [value_fan]
  rfl

theorem credit_avg (l : Branch V) (a) (r : Branch V) (b) :
    l.toss.avg (fun u => r.toss.avg (fun t =>
      (value (fan u a t b).rows rebateForm + value (fan t b u a).rows rebateForm)/2)) =
      l.weight (fun i => coef (i+1)) + coef 1*a +
      r.weight (fun i => coef (i+1)) + coef 1*b := by
  have eq (t : Branch V) (p) : (t.wing p).price = p := by cases t <;> rfl
  simp only [credit_eq,fan,headCredit,eq,avg_div,avg_add,avg_const,arms_avg,
    show coef 1 = (rebate 1:ℝ) by simp [coef]]
  ring

theorem top_balanced {w : Fan} (p : w.Good) (k) :
    ∑ i ∈ Finset.range 8, value (w.orient i).rows (offer k 0) = 0 := by
  have z := (observe w.rows (Fan.sane p)).balanced k
  simp only [observe_eq] at z
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) z
  have u : i<8 := Finset.mem_range.mp hi
  rw [twist_value _ _ _ u]
  refine value_congr _ fun x hx => ?_
  rw [twist,reoffer _ _ _ _ _ u (by decide) (Fan.sane p x hx).2.1,
    show perm i 0=i from (compose_bound u u).2]

def pairValue (a b : ℝ) (f : Fan → ℝ) (s t : Branch V) :=
  (f (fan s a t b)+f (fan t b s a))/2

theorem fan_flip (t : Branch V) (a) : t.flip.wing a = (t.wing a).flip := by cases t <;> rfl

theorem avg_center {l r : Branch V} {a b : ℝ}
    (lp : l.Pos) (ap : 0 ≤ a) (rp : r.Pos) (bp : 0 ≤ b) (k : ℕ) :
    l.toss.avg (fun s => r.toss.avg (pairValue a b (fun w => value w.rows (offer k 0)) s)) = 0 := by
  rw [average_both]
  convert (l.toss.avg_const (0:ℝ)) using 1
  apply Law.congr
  intro u hu
  convert (r.toss.avg_const (0:ℝ)) using 1
  apply Law.congr
  intro v hv
  have h := top_balanced (Pos.window ((sample hu).1.pos lp) ap ((sample hv).1.pos rp) bp) k
  norm_num [Finset.sum_range_succ,Fan.orient,side,Wing.swap,fan] at h
  simp only [pairValue,fan,fan_flip]
  linarith

end
end ST.Branch
