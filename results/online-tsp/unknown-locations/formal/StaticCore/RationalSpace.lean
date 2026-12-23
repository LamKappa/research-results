import StaticCore.CutBound

namespace OnlineRTSP.Polytope
open Network

abbrev Vec (I : Type) := I → Rat
abbrev Matrix (I : Type) := I → I → Rat
variable {I : Type}
def zero : Vec I := fun _ => 0
def plus (x y : Vec I) : Vec I := fun i => x i+y i
def scale (t : Rat) (x : Vec I) : Vec I := fun i => t*x i
def diff (x y : Vec I) : Vec I := fun i => x i-y i
def dot (l : List I) (x y : Vec I) := sumOn l (fun i => x i*y i)
def mv (l : List I) (q : Matrix I) (x : Vec I) : Vec I := fun i => dot l (q i) x
def form (l : List I) (q : Matrix I) (x y : Vec I) := dot l x (mv l q y)
def quad (l : List I) (q : Matrix I) (x : Vec I) := form l q x x
def symmetric (q : Matrix I) := ∀ i j, q i j = q j i
def PSD (l : List I) (q : Matrix I) := ∀ x, 0 ≤ quad l q x

theorem dot_swap (l : List I) (x y : Vec I) : dot l x y=dot l y x :=
  sumOn_congr _ (fun _ _ => Rat.mul_comm ..)

theorem dot_plus (l : List I) (x y z : Vec I) :
    dot l x (plus y z)=dot l x y+dot l x z := by
  simp only [dot,plus,Rat.mul_add,sumOn_add]

theorem dot_scale (l : List I) (x y : Vec I) (b : Rat) :
    dot l x (scale b y)=b*dot l x y := by
  unfold dot scale;rw [←sum_left]
  apply sumOn_congr;intro i _;grind

theorem dot_diff (l : List I) (x y z : Vec I) :
    dot l x (diff y z)=dot l x y-dot l x z := by
  have e : diff y z=plus y (scale (-1) z) := by funext i;unfold diff plus scale;grind
  rw [e,dot_plus,dot_scale];grind

theorem dot_zero (l : List I) (x : Vec I) : dot l x zero=0 := by
  simp only [dot,zero,Rat.mul_zero,all_zero]

theorem form_swap {q : Matrix I} (h : symmetric q) (l : List I) (x y : Vec I) :
    form l q x y=form l q y x := by
  simp only [form,dot,mv,←sum_left]
  rw [commute]
  apply sumOn_congr;intro i _
  apply sumOn_congr;intro j _
  rw [h j i];grind

theorem form_plus (l : List I) (q : Matrix I) (x y z : Vec I) (t : Rat) :
    form l q x (plus y (scale t z)) = form l q x y + t*form l q x z := by
  have e : mv l q (plus y (scale t z))=plus (mv l q y) (scale t (mv l q z)) := by
    funext i
    change dot l _ (plus _ _) = _
    rw [dot_plus,dot_scale];rfl
  unfold form;rw [e,dot_plus,dot_scale]

theorem quad_plus {q : Matrix I} (h : symmetric q) (l : List I) (x y : Vec I) (t : Rat) :
    quad l q (plus x (scale t y))=quad l q x+2*t*form l q x y+t*t*quad l q y := by
  unfold quad
  rw [form_plus,form_swap h _ _ x,form_swap h _ _ y,form_plus,form_plus,form_swap h _ y x]
  grind

theorem psquare (x : Rat) : 0 ≤ x*x := by
  by_cases p : 0 ≤ x
  · exact Rat.mul_nonneg p p
  · have n : 0 ≤ -x := by grind
    have := Rat.mul_nonneg n n
    grind

theorem sq_order {a b : Rat} (p : 0 ≤ a) (d : a ≤ b) : a*a ≤ b*b := by
  have c := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b+a by grind)
  grind

theorem root_order {a b : Rat} (p : 0 ≤ b) (d : a*a ≤ b*b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  have c := Rat.mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind);grind

theorem discriminate {a b c : Rat} (n : 0 ≤ c)
    (h : ∀ t : Rat, 0 ≤ a+2*t*b+t*t*c) : b*b ≤ a*c := by
  by_cases p : 0 < c
  · let t := -b/c
    have w : t*c= -b := Rat.div_mul_cancel (Rat.ne_of_gt p)
    have k := Rat.mul_nonneg (h t) n
    have eq : (a+2*t*b+t*t*c)*c = a*c+2*(t*c)*b+(t*c)*(t*c) := by grind
    rw [eq,w] at k;grind
  · have z : c=0 := by grind
    by_cases q : b=0
    · rw [q,z];grind
    have base := h 0
    have t := h ((-a-1)/b)
    rw [z,Rat.mul_zero,Rat.add_zero,Rat.mul_assoc,Rat.div_mul_cancel q] at t
    grind

theorem covariance_sq {q : Matrix I} {l : List I} (h : symmetric q) (n : PSD l q) (x y : Vec I) :
    form l q x y*form l q x y ≤ quad l q x*quad l q y := by
  apply discriminate (n y)
  intro t
  rw [←quad_plus h]
  exact n _

def adjust (q : Matrix I) (a b : Rat) (h : Vec I) : Matrix I :=
  fun i j => a*q i j - b*h i*h j

theorem symmetric_adjust {q : Matrix I} (sym : symmetric q) (a b : Rat) (h : Vec I) :
    symmetric (adjust q a b h) := by
  intro i j;unfold adjust;rw [sym i j];grind

theorem adjust_expansion (l : List I) (q : Matrix I) (h x y : Vec I) (a b : Rat) :
    form l (adjust q a b h) x y = a*form l q x y - b*dot l x h*dot l y h := by
  have e : mv l (adjust q a b h) y = diff (scale a (mv l q y)) (scale (b*dot l y h) h) := by
    funext i
    have E : adjust q a b h i = diff (scale a (q i)) (scale (b*h i) h) := rfl
    rw [mv,E,dot_swap,dot_diff,dot_scale,dot_scale,dot_swap l y (q i)]
    change _ = a*dot l (q i) y-b*dot l y h*h i
    grind
  unfold form
  rw [e,dot_diff,dot_scale,dot_scale];grind

theorem quad_adjust (l : List I) (q : Matrix I) (h x : Vec I) (a b : Rat) :
    quad l (adjust q a b h) x = a*quad l q x - b*dot l x h*dot l x h := adjust_expansion ..

end OnlineRTSP.Polytope
