import ST.Joint
import ST.Tail
namespace ST.Branch
open Law Local KSum
noncomputable section
variable {V : Type} {l r t u : Branch V} {a b : ℝ}

/-- Fresh ordinary orientations, without any conditioning on the marks. -/
def toss : Branch V → Law (Branch V)
  | .leaf v => .pure (.leaf v)
  | .node v _ l a r b =>
    l.toss.bind fun s => r.toss.bind fun t =>
      fair (.pure (node v .ordinary s a t b)) (.pure (node v .ordinary t b s a))

theorem sample (h : u ∈ t.toss) : t.Similar u ∧ u.raw := by
  induction t generalizing u with
  | leaf v =>
    obtain rfl := mem_pure.mp h
    exact ⟨.leaf v,trivial⟩
  | node v m l a r b il ir =>
    obtain ⟨s,hs,k⟩ := mem_bind.mp h
    obtain ⟨x,hx,e⟩ := mem_bind.mp k
    obtain ⟨u1,u2⟩ := il hs
    obtain ⟨v1,v2⟩ := ir hx
    rcases mem_mix.mp e with e | e
    · rw [mem_pure.mp e]
      exact ⟨.node u1 v1,rfl,u2,v2⟩
    rw [mem_pure.mp e]
    exact ⟨.swap u1 v1,rfl,v2,u2⟩

theorem avg_toss (v : V) (m l a r b) (f : Branch V → ℝ) :
    (node v m l a r b).toss.avg f =
      l.toss.avg (fun s => r.toss.avg fun t =>
        (f (node v .ordinary s a t b)+f (node v .ordinary t b s a))/2) := by
  simp only [toss,avg_bind,avg_fair,avg_pure]

theorem fair_flip (t : Branch V) (f : Branch V → ℝ) :
    t.toss.avg (fun u => f u.flip) = t.toss.avg f := by
  cases t with
  | leaf => rfl
  | node =>
    rw [avg_toss,avg_toss]
    refine Law.congr _ fun _ _ => Law.congr _ fun _ _ => ?_
    rw [flip,flip,add_comm]

theorem average_both (l r : Branch V) (f : Branch V → Branch V → ℝ) :
    l.toss.avg (fun s => r.toss.avg (f s)) =
    l.toss.avg (fun s => r.toss.avg fun t =>
      (f s t + f s t.flip + f s.flip t + f s.flip t.flip)/4) := by
  have x (s) := fair_flip r (f s)
  have y := fair_flip l (fun s => r.toss.avg (f s))
  simp only [avg_div,avg_add,x,y]
  ring

def weight : Branch V → (ℕ → ℝ) → ℝ
  | .leaf _, _ => 0
  | .node _ _ l a r b, f =>
    l.weight (fun i => f (i+1)) + f 1*a + r.weight (fun i => f (i+1)) + f 1*b

theorem weight_sum (t : Branch V) (p q : ℕ → ℝ) :
    t.weight (fun i => p i+q i) = t.weight p + t.weight q := by
  induction t generalizing p q with
  | leaf => simp [weight]
  | node _ _ _ _ _ _ il ir =>
    rw [weight,il (fun i => p (i+1)) (fun i => q (i+1)),
      ir (fun i => p (i+1)) (fun i => q (i+1)),weight,weight]
    ring

theorem weight_minus (t : Branch V) (p q : ℕ → ℝ) :
    t.weight (fun i => p i-q i) = t.weight p - t.weight q := by
  induction t generalizing p q with
  | leaf => simp [weight]
  | node _ _ _ _ _ _ il ir =>
    rw [weight,il (fun i => p (i+1)) (fun i => q (i+1)),
      ir (fun i => p (i+1)) (fun i => q (i+1)),weight,weight]
    ring

theorem weight_mul (t : Branch V) (z : ℝ) (p : ℕ → ℝ) :
    t.weight (fun i => z*p i) = z*t.weight p := by
  induction t generalizing p with
  | leaf => simp [weight]
  | node _ _ _ _ _ _ il ir =>
    rw [weight,il (fun i => p (i+1)),ir (fun i => p (i+1)),weight];ring

theorem weight_zero (t : Branch V) : t.weight (fun _ => 0) = 0 := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ _ _ il ir => rw [weight,il,ir];ring

theorem Pos.le (p : t.Pos) {f g : ℕ → ℝ} (h : ∀ i, 1 ≤ i → f i ≤ g i) :
    t.weight f ≤ t.weight g := by
  induction t generalizing f g with
  | leaf => exact le_rfl
  | node _ _ _ _ _ _ il ir =>
    rw [weight,weight]
    exact add_le_add (add_le_add
      (add_le_add (il p.1 (fun i _ => h (i+1) (by omega)))
        (mul_le_mul_of_nonneg_right (h 1 le_rfl) p.2.1))
      (ir p.2.2.1 (fun i _ => h (i+1) (by omega))))
      (mul_le_mul_of_nonneg_right (h 1 le_rfl) p.2.2.2)

theorem weight_eq (t : Branch V) {f g : ℕ → ℝ} (h : ∀ i, 1 ≤ i → f i = g i) :
    t.weight f = t.weight g := by
  induction t generalizing f g with
  | leaf => rfl
  | node _ _ _ _ _ _ il ir =>
    rw [weight,weight,h 1 le_rfl,il (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i _ => h _ (by omega)),ir (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i _ => h _ (by omega))]

def harmonic (k n : ℕ) := Anchor.bound n + (1/2:ℝ)^n * (H (k+n) - H n)

theorem harmonic_zero (k : ℕ) : harmonic k 0 = H k := by
  simp [harmonic,Anchor.bound]

theorem harmonic_step (k n : ℕ) :
    harmonic k (n+1) = (harmonic (k+1) n + harmonic 1 n)/2 := by
  have p : Anchor.bound (n+1) = Anchor.bound n + (1/2:ℝ)^n / ↑(n+1:ℕ) :=
    Finset.sum_range_succ ..
  rw [harmonic,p,harmonic,harmonic,pow_succ,show k+1+n=k+(n+1) by omega,
    Nat.add_comm 1 n,H_succ n]
  ring

theorem harmonic_one (k) : harmonic k 1 = (H (k+1)+1)/2 := by
  rw [harmonic_step k 0,harmonic_zero,harmonic_zero,show H 1=1 by norm_num [H]]

theorem harmonic_avg (t : Branch V) (k) :
    t.toss.avg (fun u => u.score k) = t.weight (harmonic k) := by
  induction t generalizing k with
  | leaf => rfl
  | node v m l a r b il ir =>
    rw [avg_toss,weight]
    simp only [ordinary_score,avg_div,avg_add,avg_const,il,ir]
    simp only [harmonic_step k,harmonic_zero,show H 1=1 by norm_num [H],div_eq_inv_mul,
      weight_mul,weight_sum]
    ring

end
end ST.Branch
