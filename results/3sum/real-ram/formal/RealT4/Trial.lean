import RealT4.RandomStep

namespace RealT4.Probability

theorem range_sum (f : ℕ → ℕ) (n m : ℕ) :
    total (List.range (n+m)) f = total (List.range n) f +
      total (List.range m) (fun k => f (n+k)) := by
  rw [List.range_add]
  simp [total,List.sum_append,Function.comp_def]

theorem modulo_sum (s l : ℕ) (f : ℕ → ℕ) :
    total (List.range (s*l)) (fun k => f (k%l)) = s*total (List.range l) f := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul,range_sum,ih,Nat.succ_mul]
    congr 1
    apply total_congr
    intro i hi
    rw [Nat.mul_comm s l,Nat.mul_add_mod,Nat.mod_eq_of_lt (List.mem_range.mp hi)]

theorem dyadic (f : ℕ → ℕ) {w h : ℕ} (hw : w ≤ h) :
    total (List.range (2^h)) (fun z => f (z%2^w)) =
      2^(h-w) * total (List.range (2^w)) f := by
  rw [← modulo_sum, ←pow_add,Nat.sub_add_cancel hw]

end RealT4.Probability

noncomputable section
namespace RealT4.Random
open RealT4.Board RealT4.Probability

variable {g : Grid} {h : ℕ}

theorem pivot_sum (cap : area g < 2^h) (t : Job) :
    4*total (List.range (mass g t)) (fun k => mass g (trial h g t k)) ≤
      3*mass g t*mass g t := by
  let V := value g t.2.1
  let f := fun a => (window g t.2).countP (keep V t.1.1 a)
  have he : total (List.range (mass g t)) (fun k => mass g (trial h g t k)) =
      total (window g t.2) f := by
    rw [← total_perm (pick_uniform (r:=t.2) cap) f,total_map]
    apply total_congr
    intro k hk
    have h₁ := List.mem_range.mp hk
    rw [trial,ite_eq_left h₁]
    exact pivot_mass (pick_ok cap h₁)
  rw [he]
  exact three_quarters V t.1.1 _

theorem rejection_bill {p m : ℕ} (h₁ : p ≤ m) (h₂ : m ≤ 2*p)
    (f : ℕ → ℕ) (extra : ∀ j ≥ p, f j = p)
    (hc : 4*total (List.range p) f ≤ 3*p*p) :
    8*total (List.range m) f ≤ 7*m*p := by
  have hs : total (List.range m) f =
      total (List.range p) f + (m-p)*p := by
    have H := range_sum f p (m-p)
    rw [Nat.add_sub_of_le h₁] at H
    rw [H, total_congr (List.range (m-p)) (g:=fun _ => p)
      (fun a _ => extra (p+a) (by omega)),total_const,List.length_range]
  have ha := Nat.mul_le_mul_right p h₂
  rw [hs,Nat.mul_sub_right_distrib]
  have ht := Nat.mul_le_mul_right p h₁
  rw [show 7*m*p=7*(m*p) by ring]
  rw [show 2*p*p=2*(p*p) by ring] at ha
  rw [show 3*p*p=3*(p*p) by ring] at hc
  omega

/-- Conditional on the complete previous history the fresh word is uniform.
Different windows may reuse the word. There is no assertion of independence
between windows in the same round. -/
theorem one_step (cap : area g < 2^h) (t : Job) :
    8*total (List.range (2^h)) (fun z => mass g (step h g z t)) ≤
     7*2^h*mass g t := by
  by_cases hz : mass g t = 0
  · simp [step,trial,hz,total_const]
  have hw : bits (mass g t) ≤ h := (Nat.log2_lt hz).mpr ((window_size g t.2).trans_lt cap)
  have hm : 2^bits (mass g t) ≤ 2*mass g t := by
    rw [bits,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le hz)
  let f := fun j => mass g (trial h g t j)
  have he := rejection_bill (fits_bits _).le hm f
    (fun j hj => by simp [f,trial,not_lt.mpr hj]) (pivot_sum cap t)
  change 8*total (List.range (2^h)) (fun z => f (z%2^bits (mass g t))) ≤ _
  rw [dyadic f hw]
  apply le_trans (le_of_eq (by ring : 8*(2^(h-bits (mass g t))*total (List.range (2^bits (mass g t))) f) =
    2^(h-bits (mass g t))*(8*total (List.range (2^bits (mass g t))) f)))
  apply le_trans (Nat.mul_le_mul_left _ he)
  have hp : (2:ℕ)^(h-bits (mass g t))*2^bits (mass g t)=2^h := by
    rw [← pow_add,Nat.sub_add_cancel hw]
  exact le_of_eq (by rw [← hp];ring)

def potential (g : Grid) (ts : List Job) := total ts (mass g)
def round (h : ℕ) (g : Grid) (z : ℕ) (ts : List Job) := ts.map (step h g z)

theorem round_bound (cap : area g < 2^h) (ts : List Job) :
    8*total (List.range (2^h)) (fun z => potential g (round h g z ts)) ≤
      7*2^h*potential g ts := by
  unfold potential round
  simp_rw [total_map]
  rw [total_exchange,← total_scale,← total_scale ts]
  exact total_le (fun t _ => one_step cap t)

end RealT4.Random
