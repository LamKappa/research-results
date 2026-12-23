import StaticCore.VolumeStep
namespace OnlineRTSP.Polytope

def orderOf (x : Rat) := x.floor.toNat.log2
def rootScale (r S : Rat) := (2:Rat)*((2^(orderOf (S/(r*r))/2):Nat):Rat)*r

theorem log_measures {x : Rat} (lo : 1 ≤ x) :
    ((2^orderOf x:Nat):Rat) ≤ x ∧ x < ((2^(orderOf x+1):Nat):Rat) := by
  let M := x.floor.toNat
  have h : 1 ≤ x.floor := Rat.le_floor_iff.mpr lo
  have one : M ≠ 0 := by unfold M;omega
  have eq : (M:Rat)=(x.floor:Rat) := by
    rw [←Rat.intCast_natCast]
    rw [show (M:Int)=x.floor by unfold M;omega]
  have cap : M < 2^(orderOf x + 1) :=
    (Nat.log2_lt one).mp (Nat.lt_succ_self M.log2)
  have b : 2^orderOf x ≤ M := by
    apply Nat.le_of_not_lt
    intro t
    have y := (Nat.log2_lt one).mpr t
    exact Nat.lt_irrefl _ y
  have lower := Rat.natCast_le_natCast.mpr b
  have upper := Rat.natCast_le_natCast.mpr (show M+1 ≤ _ from cap)
  rw [Rat.natCast_add,eq,Rat.natCast_ofNat] at upper
  rw [eq] at lower
  have t := Rat.lt_floor_add_one x
  rw [Rat.intCast_add] at t
  exact ⟨Rat.le_trans lower (Rat.floor_le _),by grind⟩

theorem integer_square {x : Rat} (lo : 1 ≤ x) :
    let z := ((2^(orderOf x/2):Nat):Rat)
    z*z ≤ x ∧ x ≤ 4*(z*z) := by
  intro z
  obtain ⟨a,b⟩ := log_measures lo
  have o : 2^(orderOf x/2)*2^(orderOf x/2) ≤ 2^orderOf x := by
    rw [←Nat.pow_add];apply Nat.pow_le_pow_right (by decide);omega
  have p : 2^(orderOf x+1) ≤ 4*(2^(orderOf x/2)*2^(orderOf x/2)) := by
    rw [←Nat.pow_add,show 4=2^2 by decide,←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide);omega
  have y := Rat.natCast_le_natCast.mpr o
  have u := Rat.natCast_le_natCast.mpr p
  rw [Rat.natCast_mul] at y
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at u
  exact ⟨Rat.le_trans y a,Rat.le_trans (Rat.le_of_lt b) u⟩

theorem sqrt_bound {r S : Rat} (p : 0 < r) (q : r*r ≤ S) : rootBand S (rootScale r S) := by
  have r2 := Rat.mul_pos p p
  have t : 1 ≤ S/(r*r) := by
    apply Rat.le_of_mul_le_mul_right _ r2
    rw [Rat.one_mul,Rat.div_mul_cancel (Rat.ne_of_gt r2)];exact q
  obtain ⟨a,b⟩ := integer_square t
  have k := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt r2)
  have z := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt r2)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt r2)] at k z
  unfold rootScale rootBand
  exact ⟨Rat.mul_pos (Rat.mul_pos (by grind) (Rat.natCast_pos.mpr (Nat.pow_pos (by decide)))) p,
    by grind,by grind⟩

variable {I : Type}

theorem direction_large {l : List I} {r : Rat} {A : Matrix I}
    (p : 0 < r) (h : thick l r A) {v : Vec I} (unit : 1 ≤ norm l v) :
    r*r ≤ quad l A v := by
  have z := Rat.mul_le_mul_of_nonneg_left unit (Rat.le_of_lt p)
  exact Rat.le_trans (sq_order (Rat.le_of_lt p) (by grind)) (h _)

end OnlineRTSP.Polytope
