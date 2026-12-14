import RealT4.Coins

noncomputable section
namespace RealT4.Random
open RealT4.Board RealT4.Probability

abbrev Tape := List (List Bool)
def rounds (h : ℕ) := 64*h
def walk (h : ℕ) (g : Grid) (zs : List ℕ) (t : Job) :=
  zs.foldr (fun z u => step h g z u) t
def beforeCleanup (h : ℕ) (g : Grid) (ts : List Job) (tape : Tape) :=
  ts.map (walk h g (tape.map number))

def pending (g : Grid) (ts : List Job) := ts.any (fun t => decide (0<mass g t))
def cleanup (g : Grid) (ts : List Job) := if pending g ts then area g else 0
def tailLength (h : ℕ) (g : Grid) (ts : List Job) (tape : Tape) :=
  cleanup g (beforeCleanup h g ts tape)

theorem potential_cap (g : Grid) (ts : List Job) :
    potential g ts ≤ ts.length * area g := by
  rw [← total_const]
  exact total_le (fun t _ => window_size _ _)

theorem cleanup_charge (g : Grid) (ts : List Job) :
    cleanup g ts ≤ area g * potential g ts := by
  unfold cleanup
  split
  · apply Nat.le_mul_of_pos_right
    rename_i h
    obtain ⟨t,ht,hm⟩ := List.any_eq_true.mp h
    have hv : 0 < mass g t := of_decide_eq_true hm
    have he := List.mem_map_of_mem (f:=mass g) ht
    exact hv.trans_le (List.single_le_sum (fun a _ => Nat.zero_le a) _ he)
  · exact Nat.zero_le _

theorem before_cons (h : ℕ) (g : Grid) (ts : List Job) (w : List Bool) (z : Tape) :
    beforeCleanup h g ts (w::z) = round h g (number w) (beforeCleanup h g ts z) := by
  unfold beforeCleanup round
  rw [List.map_map]
  rfl

variable {h : ℕ} {g : Grid}
theorem iteration (cap : area g < 2^h) (ts : List Job) (n : ℕ) :
    8^n * total (tapes h n) (fun s => potential g (beforeCleanup h g ts s)) ≤
     (7*2^h)^n * potential g ts := by
  induction n with
  | zero =>
    have he : beforeCleanup h g ts [] = ts := by change ts.map id=ts; simp
    change 8^0*total [[]] _ ≤ _
    simp [he]
  | succ n ih =>
    let a := fun s => potential g (beforeCleanup h g ts s)
    have hstep : 8 * total (tapes h (n+1)) a ≤ 7 * 2^h * total (tapes h n) a := by
      rw [total_tapes,←total_scale,←total_scale (tapes h n)]
      apply total_le
      intro z _
      have ht := round_bound cap (beforeCleanup h g ts z)
      rw [← total_perm (uniform h),total_map] at ht
      simp only [a,before_cons]
      exact ht
    change 8^(n+1)*total (tapes h (n+1)) a ≤ _
    rw [pow_succ 8,pow_succ (7*2^h), Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left (8^n) hstep)
    calc
      _ = (7*2^h)*(8^n*total (tapes h n) a) := by ring
      _ ≤ (7*2^h)*((7*2^h)^n*potential g ts) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem amplify (h : ℕ) : (2:ℕ)^(8*h) * 7^rounds h ≤ 8^rounds h := by
  unfold rounds
  rw [pow_mul,pow_mul 7,pow_mul 8,←mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem small_tail (cap : area g < 2^h) (ts : List Job) :
    2^(8*h)*total (tapes h (rounds h)) (fun s => potential g (beforeCleanup h g ts s)) ≤
      (tapes h (rounds h)).length*potential g ts := by
  let A := total (tapes h (rounds h)) (fun s => potential g (beforeCleanup h g ts s))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 7^rounds h by positivity)
  rw [tapes_length]
  calc
    _ = (2^(8*h)*7^rounds h)*A := by unfold A; ring
    _ ≤ 8^rounds h*A := Nat.mul_le_mul_right _ (amplify h)
    _ ≤ (7*2^h)^rounds h*potential g ts := iteration cap _ _
    _ = _ := by rw [mul_pow];ring

theorem total_cleanup (cap : area g < 2^h) (ts : List Job)
    (budget : area g * potential g ts ≤ 2^(8*h)) :
    total (tapes h (rounds h)) (tailLength h g ts) ≤ (tapes h (rounds h)).length := by
  let p := fun s => potential g (beforeCleanup h g ts s)
  let r := tapes h (rounds h)
  have h₀ : total r (tailLength h g ts) ≤ total r (fun s => area g*p s) :=
    total_le (fun _ _ => cleanup_charge g _)
  rw [total_scale] at h₀
  apply h₀.trans
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(8*h) by positivity)
  calc
    _ = area g * (2^(8*h)*total r p) := by ring
    _ ≤ area g * (r.length * potential g ts) := Nat.mul_le_mul_left _ (small_tail cap ts)
    _ = area g * potential g ts * r.length := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ budget

/-- The deterministic phase is costed on every tape on which it is actually run. -/
theorem cleanup_expected (cap : area g < 2^h) (ts : List Job)
    (budget : area g * potential g ts ≤ 2^(8*h)) (base : ℕ) :
    total (tapes h (rounds h)) (fun s => (base+1)*(1+tailLength h g ts s)) ≤
      (tapes h (rounds h)).length * (2*(base+1)) := by
  rw [total_scale,total_sum,total_const]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (total_cleanup cap ts budget) _))
  exact le_of_eq (by ring)

end RealT4.Random
