import Candidate.Offline2087.Isolation
import Candidate.BitBisect

/-! A finite rational grid implements generic endpoint samples.
No monotonicity of the pruned prize is used. The bit machine for
Polytope.binaryMin only uses its number of bisections. -/
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Polytope

theorem neighbors (f : Nat → Bool) {k l u : Nat} (r : l ≤ u)
    (low : f (l-1)=false) (high : f u=true) (fuel : u-l < 2^k) :
    let v := halve f k l u
    f (v-1)=false ∧ f v=true ∧ l ≤ v ∧ v ≤ u := by
  induction k generalizing l u with
  | zero =>
    rw [Nat.pow_zero] at fuel
    have h : l=u := by omega
    subst u;exact ⟨low,high,Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    rw [Nat.pow_succ] at fuel
    rw [halve];split
    · next h =>
      have q : l=u := by omega
      subst u;exact ⟨low,high,Nat.le_refl _,Nat.le_refl _⟩
    · dsimp only
      split
      · next h =>
        have e := ih (u:=(l+u)/2) (by omega) low h (by omega)
        exact ⟨e.1,e.2.1,e.2.2.1,Nat.le_trans e.2.2.2 (by omega)⟩
      · next h =>
        have p : f (((l+u)/2+1)-1)=false := by rw [Nat.add_sub_cancel];grind
        have e := ih (l:=(l+u)/2+1) (by omega) p high (by omega)
        exact ⟨e.1,e.2.1,Nat.le_trans (by omega) e.2.2.1,e.2.2.2⟩

theorem adjacent (f : Nat → Bool) (top : Nat) (low : f 0=false) (high : f top=true) :
    let v := binaryMin f top
    f (v-1)=false ∧ f v=true ∧ 0<v ∧ v ≤ top := by
  have z : top≠0 := by intro t;subst top;grind
  have m : top-0 < 2^(digits top) := by
    rw [Nat.sub_zero];exact (Nat.log2_lt z).mp (by unfold digits;omega)
  have p := neighbors f (Nat.zero_le _) low high m
  refine ⟨p.1,p.2.1,?_,p.2.2.2⟩
  have h := p.2.1
  change 0 < halve f (digits top) 0 top
  by_cases t : halve f (digits top) 0 top=0
  · rw [t] at h;grind
  · omega

def sample (M j : Nat) := ((j:Rat)*M+1)/((M:Rat)*M)

theorem sample_mul {M : Nat} (p : 0<M) (j : Nat) :
    sample M j*((M:Rat)*M) = (j:Rat)*M+1 := by
  have a := Rat.natCast_pos.mpr p
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos a a))

theorem sample_positive {M : Nat} (p : 0<M) (j : Nat) : 0<sample M j := by
  have q := Rat.natCast_pos.mpr p
  apply (Rat.mul_lt_mul_right (Rat.mul_pos q q)).mp
  rw [Rat.zero_mul,sample_mul p]
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=j)) (Rat.le_of_lt q)
  grind

theorem sample_generic {M F : Nat} (p : F<M) (j : Nat) : ¬SmallPoint F (sample M j) := by
  rintro ⟨k,h,b,u,z⟩
  have q : (M:Int) ∣ (k:Int) := by
    refine ⟨(M:Int)*u-(k:Int)*j,?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast]
    have a := congrArg (fun x => x*((M:Rat)*M)) z
    have t := congrArg (fun x => (k:Rat)*x) (sample_mul (M:=M) (by omega) j)
    grind
  have r := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs q (by omega)
  omega

theorem sample_gap {M F : Nat} (p : F*F<M) (j : Nat) :
    sample M j < sample M (j+1) ∧
    (F:Rat)*F*(sample M (j+1)-sample M j) < 1 := by
  have k : 0<M := by omega
  have n := Rat.natCast_pos.mpr k
  have a := sample_mul k j
  have b := sample_mul k (j+1)
  rw [Rat.natCast_add,Rat.natCast_ofNat] at b
  have e : (sample M (j+1)-sample M j)*(M:Rat)=1 := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ n <;> grind
  have f := Rat.natCast_lt_natCast.mpr p
  rw [Rat.natCast_mul] at f
  constructor
  · apply (Rat.mul_lt_mul_right n).mp;grind
  · apply (Rat.mul_lt_mul_right n).mp
    rw [Rat.mul_assoc _ (_-_ : Rat),e,Rat.mul_one,Rat.one_mul];exact f

theorem bracket {M F top : Nat} (width : F*F<M) (gen : F<M)
    (f : Nat → Bool) (low : f 0=false) (high : f top=true) :
    let j := binaryMin f top
    let u := sample M (j-1)
    let v := sample M j
    f (j-1)=false ∧ f j=true ∧ 0<u ∧ u<v ∧ ¬SmallPoint F u ∧ ¬SmallPoint F v ∧
      ∀ x y, SmallPoint F x → SmallPoint F y → u ≤ x ∧ x ≤ v → u ≤ y ∧ y ≤ v → x=y := by
  let j := binaryMin f top
  obtain ⟨a,b,c,_⟩ := adjacent f top low high
  have h : 0<j := c
  have z := sample_gap width (j-1)
  rw [Nat.sub_add_cancel h] at z
  exact ⟨a,b,sample_positive (by omega) _,z.1,sample_generic gen _,sample_generic gen _,
    fun _ _ m n => at_most_one z.2 m n⟩

end Offline2087.Growth
