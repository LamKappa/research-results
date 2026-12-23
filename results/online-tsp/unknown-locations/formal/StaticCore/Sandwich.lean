import StaticCore.RationalSpace
namespace OnlineRTSP.Polytope
open Network

variable {I : Type}

def mag (x : Rat) := max x (-x)
def norm (l : List I) (x : Vec I) := sumOn l (fun i => mag (x i))
def normSq (l : List I) (x : Vec I) := dot l x x

theorem mag_nn (x) : 0 ≤ mag x := by unfold mag;grind
theorem mag_self (x) : x ≤ mag x := by unfold mag;grind
theorem mag_eq (x) : mag x*mag x=x*x := by
  by_cases e : 0 ≤ x
  · rw [show mag x=x by unfold mag;grind]
  · rw [show mag x= -x by unfold mag;grind];grind

theorem mag_mul (x y : Rat) : mag (x*y) = mag x*mag y := by
  have h : mag (x*y)*mag (x*y)=mag x*mag y*(mag x*mag y) := by
    rw [mag_eq,show mag x*mag y*(mag x*mag y)=mag x*mag x*(mag y*mag y) by grind,
      mag_eq,mag_eq];grind
  have n := Rat.mul_nonneg (mag_nn x) (mag_nn y)
  exact Rat.le_antisymm (root_order n (show _ ≤ _ by rw [h];exact Rat.le_refl))
    (root_order (mag_nn _) (show _ ≤ _ by rw [h];exact Rat.le_refl))

theorem norm_nonneg (l : List I) (x : Vec I) :
    0 ≤ norm l x := nn_sum (fun _ _ => mag_nn _)

theorem norm_ge {v : I} {l : List I} (m : v ∈ l) (x : Vec I) :
    mag (x v) ≤ norm l x := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    change mag (x v) ≤ mag (x i)+norm l x
    rcases List.mem_cons.mp m with rfl|p
    · have := norm_nonneg l x;grind
    · have := mag_nn (x i);have := ih p;grind

theorem norm_sq_nonneg (l : List I) (x : Vec I) :
    0 ≤ normSq l x := nn_sum (fun _ _ => psquare _)

theorem coordinate_sum_bound {l : List I} {x : Vec I} {a : Rat}
    (h : ∀ i ∈ l, mag (x i) ≤ a) (z : Vec I) :
    mag (dot l z x) ≤ norm l z * a := by
  induction l with
  | nil => change mag 0 ≤ (0:Rat)*a;unfold mag;grind
  | cons i l ih =>
    have t := ih (fun j k => h j (.tail _ k))
    have b := Rat.mul_le_mul_of_nonneg_left (h i (.head _)) (mag_nn (z i))
    rw [←mag_mul] at b
    have tri (u v) : mag (u+v) ≤ mag u+mag v := by unfold mag;grind
    change mag (z i*x i+dot l z x) ≤ (mag (z i)+norm l z)*a
    apply Rat.le_trans (tri ..)
    grind

theorem norm_sq_bound (l : List I) (x : Vec I) :
    norm l x*norm l x ≤ (l.length:Rat)*normSq l x := by
  have one (i) (j) : 2*mag (x i)*mag (x j) ≤ x i*x i+x j*x j := by
    have h := psquare (mag (x i)-mag (x j))
    have a := mag_eq (x i);have b := mag_eq (x j);grind
  have row (i) : 2*mag (x i)*norm l x ≤ (l.length:Rat)*(x i*x i)+normSq l x := by
    have k := sumOn_mono l (fun j _ => one i j)
    rw [sum_left,sumOn_add,sumOn_constant] at k
    exact k
  have c := sumOn_mono l (fun i _ => row i)
  rw [sum_scale,sum_left,sumOn_add,sum_left,sumOn_constant] at c
  change 2*norm l x*norm l x ≤ (l.length:Rat)*normSq l x+(l.length:Rat)*normSq l x at c
  grind

def Around (l : List I) (r : Rat) (m y : Vec I) :=
  ∀ i ∈ l, mag (y i-m i) ≤ r

def completeBox (l : List I) (r : Rat) (F : Vec I → Prop) :=
  ∃ y, ∀ u, Around l r y u → F u

structure Ellipsoid (I : Type) where
  center : Vec I
  shape : Matrix I

def Inside (l : List I) (a : Ellipsoid I) (x : Vec I) :=
  ∀ z : Vec I, dot l z (diff x a.center)*dot l z (diff x a.center) ≤ quad l a.shape z

def Encloses (l : List I) (a : Ellipsoid I) (F : Vec I → Prop) := ∀ x, F x → Inside l a x

def thick (l : List I) (r : Rat) (q : Matrix I) :=
  ∀ z : Vec I, (r*norm l z)*(r*norm l z) ≤ quad l q z

def aim (r : Rat) (z : Vec I) := fun i => if 0 ≤ z i then r else -r

theorem directed (l : List I) (r : Rat) (z : Vec I) : dot l z (aim r z) = r*norm l z := by
  rw [dot,norm,←sum_left]
  apply sumOn_congr;intro i _
  unfold aim
  split
  · rename_i k;rw [show mag (z i)=z i by unfold mag;grind];grind
  · rename_i k;rw [show mag (z i)= -z i by unfold mag;grind];grind

theorem robust {l : List I} {r : Rat} {a : Ellipsoid I} {F : Vec I → Prop}
    (nn : 0 ≤ r) (contains : completeBox l r F) (encloses : Encloses l a F) :
    thick l r a.shape := by
  obtain ⟨y,b⟩ := contains
  intro z
  have w1 : Around l r y (plus y (aim r z)) := by
    intro i _
    unfold plus aim mag;split <;> grind
  have w2 : Around l r y (diff y (aim r z)) := by
    intro i _
    unfold diff aim mag;split <;> grind
  have p := encloses _ (b _ w1) z
  have q := encloses _ (b _ w2) z
  simp only [dot_diff,dot_plus,directed] at p q
  have k := psquare (dot l z y-dot l z a.center)
  grind

end OnlineRTSP.Polytope
