import StaticCore.Volume
namespace OnlineRTSP.Polytope
def pace (n : Nat) := 1/(2048*((n:Rat)+1))
def decay (n : Nat) := 1-pace n/64

theorem pace_bounds (n : Nat) :
    0 < pace n ∧ pace n ≤ 1/8 ∧ 16*pace n*pace n*(n:Rat) ≤ pace n/128 := by
  have nn := Rat.natCast_nonneg (a:=n)
  have p : 0 < 2048*((n:Rat)+1) := by grind
  have eq : pace n*(2048*((n:Rat)+1))=1 := Rat.div_mul_cancel (Rat.ne_of_gt p)
  have a : 0 < pace n := by
    rw [←Rat.mul_lt_mul_right p,eq];grind
  have b := Rat.mul_nonneg (Rat.le_of_lt a) nn
  have z := congrArg (fun q : Rat => q * pace n) eq
  have m := psquare (pace n)
  exact ⟨a,by grind,by grind⟩

theorem decay_range (n : Nat) : 0 < decay n ∧ decay n < 1 := by
  have a := pace_bounds n
  unfold decay;grind

theorem small_power {a : Rat} (pos : 0 ≤ a) (n : Nat) :
    (1+a)^n*(1-(n:Rat)*a) ≤ 1 := by
  induction n with
  | zero => rw [Rat.pow_zero];grind
  | succ n ih =>
    have p := Rat.pow_nonneg (n:=n) (show 0 ≤ 1+a by grind)
    have d := Rat.mul_nonneg (Rat.natCast_pos.mpr (Nat.zero_lt_succ n) |> Rat.le_of_lt) (psquare a)
    rw [Rat.pow_succ,Rat.mul_assoc]
    have aux : (1+a)*(1-((n+1:Nat):Rat)*a) ≤ 1-(n:Rat)*a := by
      simp only [Rat.natCast_add,Rat.natCast_ofNat] at d ⊢
      grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left aux p) ih

theorem above_unit {a : Rat} (h : 1 ≤ a) (n : Nat) : 1 ≤ a^n := by
  induction n with
  | zero => rw [Rat.pow_zero];exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ]
    have u := px (by grind) ih (by grind) h
    rwa [Rat.one_mul] at u

theorem growth_power (n : Nat) :
    (growth (pace n))^n ≤ 1+pace n/64 := by
  obtain ⟨p,k,b⟩ := pace_bounds n
  have q := psquare (pace n)
  have h := small_power (show 0 ≤ 16*pace n*pace n by grind) n
  have w : pace n*pace n ≤ pace n/8 := by
    have := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt p);grind
  have low : 0 < 1-(n:Rat)*(16*pace n*pace n) := by grind
  apply Rat.le_of_mul_le_mul_right _ low
  apply Rat.le_trans h
  have a := Rat.mul_le_mul_of_nonneg_right b (show 0 ≤ 1+pace n/64 by grind)
  grind

theorem rank_contract {E : Rat} (n : Nat) (m : 0<n) (r : 1/16 ≤ E) :
    let k := pace n
    let a := growth k
    a^n*(a-shrink k*E) ≤ a*decay n := by
  intro k a
  have p : 0 < k := (pace_bounds n).1
  have t : 1 ≤ a := by have := psquare k;unfold a growth;grind
  have r1 : a ≤ a^n := by
    obtain ⟨b,q⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt m)
    have u := Rat.mul_le_mul_of_nonneg_right (above_unit t b) (show 0 ≤ a by grind)
    rw [Rat.one_mul] at u;rw [q,Rat.pow_succ];exact u
  have l : a*k/32 ≤ a^n*(shrink k*E) := by
    have u := Rat.mul_le_mul_of_nonneg_left r (show 0 ≤ shrink k by unfold shrink;grind)
    have v : k/32 ≤ shrink k*E := by unfold shrink at *;grind
    have h := px (show 0 ≤ a by grind) r1 (show 0 ≤ k/32 by grind) v
    grind
  have v : a^n ≤ 1+k/64 := growth_power n
  have hi := Rat.mul_le_mul_of_nonneg_right v (show 0 ≤ a by grind)
  change _ ≤ a*(1-k/64)
  grind

variable {I : Type} [DecidableEq I]

theorem progress_det {l : List I} {r s : Rat} {a : Ellipsoid I} {v : Vec I}
    (nd : l.Nodup) (count : 0 < l.length) (pr : 0 < r)
    (sym : symmetric a.shape) (old : thick l r a.shape) (strong : 0 < quad l a.shape v)
    (ratio : rootBand (quad l a.shape v) s)
    (new : thick l r (update l r (pace l.length) a v s).shape) :
    det l (update l r (pace l.length) a v s).shape ≤ decay l.length * det l a.shape := by
  let k := pace l.length
  have ⟨kp,ks,_⟩ := pace_bounds l.length
  have nice := rounding kp pr old v s
  have q := updated_energy nd pr sym old strong ratio (Rat.le_of_lt kp) ks nice
  have u := rank_contract l.length count q
  have measured := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt (det_positive nd pr sym old))
  have eq := determinant_rank_one nd pr sym old (a:=growth k) (b:=shrink k)
    (h:=axis l a.shape v s (k*r)) new
  have pos : 0 < growth k := by have := psquare k;unfold growth;grind
  apply Rat.le_of_mul_le_mul_left _ pos
  change growth k*det l (adjust _ _ _ _) ≤ _
  rw [eq,←Rat.mul_assoc]
  exact measured

end OnlineRTSP.Polytope
