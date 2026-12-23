import StaticCore.RoundedAxis
namespace OnlineRTSP.Polytope

variable {I : Type}

/-- A separating normal points outwards. It is tested only at the
    current center. The update is independent of a feasible witness. -/
def supports (l : List I) (F : Vec I → Prop) (v c : Vec I) :=
  ∀ x, F x → dot l v (diff x c) ≤ 0

def advance (a : Ellipsoid I) (k : Rat) (h : Vec I) : Ellipsoid I :=
  ⟨diff a.center (scale k h),adjust a.shape (growth k) (shrink k) h⟩

theorem center_shift {l : List I} {a : Ellipsoid I} {x h v : Vec I}
    {k s : Rat} (kp : 0 ≤ k) (ks : k ≤ 1/8)
    (sym : symmetric a.shape) (inside : Inside l a x)
    (point : dot l v (diff x a.center) ≤ 0)
    (size : rootBand (quad l a.shape v) s)
    (aligned : approximates l a.shape v h s k) :
    Inside l (advance a k h) x := by
  let d := diff x a.center
  let u := -dot l v d/s
  have orient := scaled_component size point (inside v)
  intro z
  let t := dot l z d
  let H := dot l z h
  let e := H-form l a.shape z v/s
  have old := inside z
  have positive : 0 ≤ quad l a.shape z-t*t := by
    change t*t ≤ _ at old;grind
  have residual : (H+u*t-e)*(H+u*t-e) ≤ quad l a.shape z-t*t := by
    have eq : H+u*t-e=(form l a.shape z v-dot l z d*dot l v d)/s := by
      unfold e u t; simp only [Rat.div_def];grind
    rw [eq]
    exact divide_off size.1 positive size.2.1 (support_schur z v sym inside)
  have result := drop_estimate kp ks orient.1 orient.2 old residual (aligned z)
  have new : dot l z (diff x (advance a k h).center)=t+k*H := by
    unfold t d H
    simp only [advance,dot_diff,dot_scale]
    grind
  rw [new]
  simp only [advance,quad_adjust]
  exact result

def update (l : List I) (r k : Rat) (a : Ellipsoid I) (v : Vec I) (s : Rat) :=
  advance a k (axis l a.shape v s (k*r))

theorem update_safe {l : List I} {a : Ellipsoid I} {F : Vec I → Prop}
    {r k s : Rat} {v : Vec I} (rp : 0 < r) (kp : 0 < k) (ks : k ≤ 1/8)
    (sym : symmetric a.shape) (inside : Encloses l a F)
    (room : completeBox l r F) (cut : supports l F v a.center)
    (size : rootBand (quad l a.shape v) s) :
    symmetric (update l r k a v s).shape ∧ Encloses l (update l r k a v s) F := by
  have h := rounding kp rp (robust (Rat.le_of_lt rp) room inside) v s
  exact ⟨symmetric_adjust sym _ _ _,fun x m =>
    center_shift (Rat.le_of_lt kp) ks sym (inside x m) (cut x m) size h⟩

end OnlineRTSP.Polytope
