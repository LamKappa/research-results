import StaticCore.ShiftCenter

namespace OnlineRTSP.Polytope

variable {I : Type}

def schur (i : I) (A : Matrix I) := adjust A 1 (1/A i i) (A i)
def rest (i : I) (A : Matrix I) (z : Vec I) := diff z (scale (z i/A i i) (A i))

def det : List I → Matrix I → Rat
  | [], _ => 1
  | i::l,A => A i i * det l (schur i A)
def energy : List I → Matrix I → Vec I → Rat
  | [],_,_ => 0
  | i::l,A,z => z i*z i / A i i + energy l (schur i A) (rest i A z)

theorem dot_cons (l : List I) (i : I) (x y : Vec I) :
    dot (i::l) x y=x i*y i+dot l x y := rfl

theorem form_cons {A : Matrix I} (sym : symmetric A) (l : List I) (i : I) (x y : Vec I) :
    form (i::l) A x y = x i*(A i i*y i+dot l (A i) y) +
        dot l x (A i)*y i + form l A x y := by
  have eq : mv (i::l) A y=plus (scale (y i) (A i)) (mv l A y) := by
    funext j
    change dot (i::l) (A j) y=y i*A i j+dot l (A j) y
    rw [dot_cons,sym j i,Rat.mul_comm (A i j)]
  unfold form
  rw [dot_cons]
  have c : mv (i::l) A y i=A i i*y i+dot l (A i) y := rfl
  rw [c,eq,dot_plus,dot_scale];grind

theorem quad_cons {A : Matrix I} (sym : symmetric A) (l : List I) (i : I) (z : Vec I) :
    quad (i::l) A z = A i i*z i*z i + 2*z i*dot l z (A i)+quad l A z := by
  unfold quad;rw [form_cons sym,dot_swap _ (A i)];grind

theorem schur_value {A : Matrix I} (sym : symmetric A) (l : List I) (i : I) (z : Vec I) :
    quad (i::l) A z =
    quad l (schur i A) z + (A i i*z i*z i + 2*z i*dot l z (A i) +
      dot l z (A i)*dot l z (A i)/(A i i)) := by
  rw [quad_cons sym,schur,quad_adjust]
  simp only [Rat.div_def];grind

theorem dot_right_eq {x y : Vec I} {l : List I} (h : ∀ i ∈ l, x i=y i) (z : Vec I) :
    dot l z x=dot l z y := sumOn_congr _ (fun i m => by rw [h _ m])

theorem form_eq {x y : Vec I} {l : List I} (h : ∀ i ∈ l, x i=y i)
    (q : Matrix I) : quad l q x=quad l q y := by
  have e : mv l q x=mv l q y := by funext i;exact dot_right_eq h _
  unfold quad form
  rw [e,dot_swap,dot_right_eq h,dot_swap]

theorem complete_square {a : Rat} (p : 0 < a) (v u : Rat) :
    a*v*v+2*v*u+u*u/a = (a*v+u)*(a*v+u)/a := by
  have w := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  simp only [Rat.div_def];grind

variable [DecidableEq I]

def withEntry (i : I) (a : Rat) (z : Vec I) : Vec I := fun j => if j=i then a else z j
def unit (i : I) := withEntry i 1 zero

theorem unit_at (i : I) : unit i i=1 := by simp [unit,withEntry]

theorem unit_dot {i : I} {l : List I} (nd : l.Nodup) (m : i ∈ l)
    (z : Vec I) : dot l (unit i) z=z i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [dot_cons]
    obtain ⟨u,d⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|m
    · have p : ∀ j ∈ l, unit i j=zero j := by
        intro j mem
        have ne : j≠i := by intro e;subst j;contradiction
        simp [unit,withEntry,ne]
      rw [unit_at,dot_swap,dot_right_eq p,dot_zero];grind
    · have e : j ≠ i := by intro h;subst j;contradiction
      rw [ih d m]
      simp [unit,withEntry,e,zero];grind

theorem pos_pivot {i : I} {l : List I} (nd : l.Nodup) (m : i ∈ l)
    {r : Rat} {A : Matrix I} (pr : 0 < r) (h : thick l r A) :
    r*r ≤ A i i ∧ 0 < A i i := by
  have q := h (unit i)
  rw [quad,form,unit_dot nd m,mv,dot_swap,unit_dot nd m] at q
  have t := norm_ge m (unit i)
  rw [unit_at] at t
  have b := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ norm l (unit i) by unfold mag at t;grind)
    (Rat.le_of_lt pr)
  have k := sq_order (Rat.le_of_lt pr) (show r ≤ r*norm l (unit i) by grind)
  have z := Rat.mul_pos pr pr
  grind

theorem thick_tail {i : I} {l : List I} (nd : (i::l).Nodup)
    {r : Rat} {A : Matrix I} (pr : 0 < r) (sym : symmetric A) (h : thick (i::l) r A) :
    thick l r (schur i A) := by
  intro z
  have p := (pos_pivot nd (.head _) pr h).2
  let amount := -dot l z (A i)/A i i
  let u := withEntry i amount z
  have mi : u i=amount := by simp [u,withEntry]
  have keep (j) (m : j ∈ l) : u j=z j := by
    have ne : j≠i := by intro e;subst j;exact (List.nodup_cons.mp nd).1 m
    simp [u,withEntry,ne]
  have eq := h u
  have t : dot l u (A i)=dot l z (A i) := by rw [dot_swap,dot_right_eq keep,dot_swap]
  have cancel : A i i*amount+dot l z (A i)=0 := by
    rw [Rat.mul_comm,show amount*A i i= -dot l z (A i) from Rat.div_mul_cancel (Rat.ne_of_gt p)]
    grind
  rw [schur_value sym,t,mi,complete_square p,cancel,form_eq keep] at eq
  have nx : norm l z ≤ norm (i::l) u := by
    have nk : norm l u=norm l z := sumOn_congr _ (fun j m => by rw [keep j m])
    change norm l z ≤ mag (u i)+norm l u
    have z := mag_nn (u i);grind
  have d := sq_order (Rat.mul_nonneg (Rat.le_of_lt pr) (norm_nonneg l z))
    (Rat.mul_le_mul_of_nonneg_left nx (Rat.le_of_lt pr))
  apply Rat.le_trans d
  simp only [Rat.div_def,Rat.zero_mul,Rat.add_zero] at eq
  exact eq

end OnlineRTSP.Polytope
