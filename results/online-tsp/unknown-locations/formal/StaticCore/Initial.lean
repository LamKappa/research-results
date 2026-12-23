import StaticCore.RootBand
namespace OnlineRTSP.Polytope
open Network
variable {I : Type} [DecidableEq I]

def scalar (a : Rat) : Matrix I := fun i j => if i=j then a else 0
def radiusSq (n : Nat) (B : Rat) := (n:Rat)*(B*B)
def initial (I : Type) [DecidableEq I] (n : Nat) (B : Rat) : Ellipsoid I :=
  ⟨zero,scalar (radiusSq n B)⟩

theorem scalar_symm (a : Rat) : symmetric (scalar a : Matrix I) := by
  intro i j;unfold scalar;grind

theorem scalar_value {l : List I} (nd : l.Nodup) (a : Rat) (z : Vec I) :
    quad l (scalar a) z = a*normSq l z := by
  unfold quad form normSq dot
  rw [←sum_left]
  apply sumOn_congr
  intro i m
  have e : scalar a i = scale a (unit i) := by
    funext j
    unfold scalar scale unit withEntry zero
    grind
  change z i*dot l (scalar a i) z=a*(z i*z i)
  rw [e,dot_swap,dot_scale,dot_swap,unit_dot nd m];grind

theorem initial_contains {l : List I} (nd : l.Nodup) {x : Vec I} {B : Rat}
    (h : ∀ i ∈ l, mag (x i) ≤ B) : Inside l (initial I l.length B) x := by
  intro z
  have a := sq_order (mag_nn _) (coordinate_sum_bound h z)
  rw [mag_eq] at a
  have b := Rat.mul_le_mul_of_nonneg_right (norm_sq_bound l z) (psquare B)
  simp only [initial,dot_diff,dot_zero,scalar_value nd,radiusSq]
  grind

def diagonal (l : List I) (A : Matrix I) (a : Rat) :=
  ∀ i ∈ l, ∀ j ∈ l, A i j=scalar a i j

theorem diagonal_det {l : List I} (nd : l.Nodup) {A : Matrix I} {a : Rat}
    (e : diagonal l A a) : det l A = a^l.length := by
  induction l generalizing A with
  | nil => rw [det,List.length_nil,Rat.pow_zero]
  | cons i l ih =>
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp nd
    have p : A i i=a := by rw [e i (.head _) i (.head _)];simp [scalar]
    have t : diagonal l (schur i A) a := by
      intro u m v n
      have nu : i ≠ u := by intro eq;subst u;contradiction
      have z : A i u=0 := by rw [e i (.head _) u (.tail _ m)];simp [scalar,nu]
      simp only [schur,adjust,z,e u (.tail _ m) v (.tail _ n)];grind
    rw [det,p,ih d t,List.length_cons,Rat.pow_succ,Rat.mul_comm]

theorem start_det {l : List I} (nd : l.Nodup) (B : Rat) :
    det l (initial I l.length B).shape=(radiusSq l.length B)^l.length :=
  diagonal_det nd (fun _ _ _ _ => rfl)

end OnlineRTSP.Polytope
