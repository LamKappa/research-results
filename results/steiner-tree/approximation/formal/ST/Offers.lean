import ST.Quotes
/-! Numerical obligations for a genuine menu. Only attainable static
prices and the realized protected discount occur in the premises. -/
namespace ST.Local
open Deal
variable {E : Type}

theorem Input.plane (p : Input E) {i} (hi : i<8) (u v m : ℕ) :
    p.eval (piece i u v m) =
      let b := p.read i u v
      let z : ℝ := match m with
        | 0 => g b
        | 1 => slip b
        | 2 => M b
        | 3 => N b + Deal.gr b
        | 4 => N b
        | _ => alt b
      (z - b .tax) / (((3+u+v:ℕ):ℝ) + if m=1 then 1 else 0) := by
  rw [show piece i u v m = fun h s => (numer i u v m h s -
        fee i (3+u+v) h s) / (↑(3+u+v+(if m = 1 then 1 else 0):ℕ) : ℚ) by
      funext h s;exact piece_eq ..,
    p.eval_div,p.eval_sub,p.eval_numer i u v m hi]
  rw [Rat.cast_natCast,Nat.cast_add (3+u+v)]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rfl

theorem fifth (a b x : ℝ) (d : ℕ) :
    (max a b - x) / d = max ((a-x)/d) ((b-x)/d) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right (by linarith : a-x ≤ b-x)
      (Nat.cast_nonneg _))]
  rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right (by linarith : b-x ≤ a-x)
    (Nat.cast_nonneg _))]

theorem Input.five (p : Input E) {i} (hi : i<8) (u v : ℕ) :
    ∃ j < 5, p.eval (piece i u v j) ≤ f (3+u+v) (p.read i u v) ∧
      (j=4 → p.eval (piece i u v 5) ≤ f (3+u+v) (p.read i u v)) := by
  let b := p.read i u v
  let d := 3+u+v
  let e := fun j => p.eval (piece i u v j)
  have z : low d b = min (e 0) (min (e 1) (min (e 2) (min (e 3) (max (e 4) (e 5))))) := by
    simp only [low,fifth,e,p.plane hi,show (0:ℕ) ≠ 1 by decide,show (2:ℕ)≠1 by decide,
      show (3:ℕ) ≠ 1 by decide,show (4:ℕ)≠1 by decide,show (5:ℕ) ≠ 1 by decide,
      ite_true,ite_false,add_zero]
    rfl
  have h : low d b ≤ f d b := le_max_right ..
  rw [z,min_le_iff,min_le_iff,min_le_iff,min_le_iff,max_le_iff] at h
  rcases h with h|h|h|h|⟨h,k⟩
  · exact ⟨0,by decide,h,by intro e;contradiction⟩
  · exact ⟨1,by decide,h,by intro e;contradiction⟩
  · exact ⟨2,by decide,h,by intro e;contradiction⟩
  · exact ⟨3,by decide,h,by intro e;contradiction⟩
  exact ⟨4,by decide,h,fun _ => k⟩

theorem balanced (k h s : ℕ) (hh : 1 ≤ h) (hs : s < slotCount h) :
    ∑ i ∈ Finset.range 8, offer k i h s = 0 := by
  by_cases e : h=1
  · subst h
    change s < 2 at hs
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;>
      norm_num [Finset.sum_range_succ,offer,original,mean,side] <;> ring
  have sh : hm h = hm (h-1) + inv h := by
    simpa [Nat.sub_add_cancel hh] using hm_step (h-1)
  rw [slotCount,ite_eq_right e] at hs
  rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [Finset.sum_range_succ,offer,original,mean,fstArm,sndArm,side,e] <;> linarith

theorem Input.balanced (p : Input E) (k : ℕ) :
    ∑ i ∈ Finset.range 8, p.eval (offer k i) = 0 := by
  simp only [eval]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [←Finset.sum_mul,←Rat.cast_sum,Local.balanced _ _ _ (p.positive e he) (p.valid e he)]
  simp

theorem Input.nn_eval (p : Input E) {k} {a : ℝ} (h : ∀ i < 12, p.eval (offer k i) ≤ a) :
    0 ≤ a := by
  have t := Finset.sum_le_sum (s:=Finset.range 8) (fun i hi =>
    h i ((Finset.mem_range.mp hi).trans (by decide : 8<12)))
  rw [p.balanced,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at t
  norm_num at t;linarith

theorem Input.bound (p : Input E) {a b : ℝ}
    (one : ∀ i<12, p.eval (offer 1 i) ≤ a)
    (three : ∀ i<12, p.eval (offer 3 i) ≤ b)
    (more : ∀ i<8, ∀ u<4, ∀ v<4,
      p.eval (offer 1 i) + f (3+u+v) (p.read i u v) ≤ a) :
    p.credit ≤ rates.r*a + rates.t*b := by
  apply Gain.any_height
  refine ⟨p.nn_eval one,p.nn_eval three,one,three,?_⟩
  intro n hn
  have hi := Nat.mod_lt n (by decide : 0<8)
  obtain ⟨j,hj,h,l⟩ := p.five hi (n/32) (n/8%4)
  have c := more _ hi (n/32) (by omega) (n/8%4) (by omega)
  unfold action
  exact ⟨j,hj,by rw [p.eval_add];linarith,fun e => by rw [p.eval_add];linarith [l e]⟩

end ST.Local
