import DD.Tile.Box
/-! Lifting a real height and aperture into the joint price mesh. -/
namespace DD.Tile
open Finset
noncomputable section
abbrev Node := ℚ × ℚ

namespace Line
def meet (f g : Line) : Node :=
  ((f.b*g.c - g.b*f.c) / f.det g, (g.a*f.c - f.a*g.c) / f.det g)

def test (f : Line) (r : Node) : ℚ := f.a*r.1+f.b*r.2+f.c
end Line

namespace Point
def ofQ (r : Node) : Point := ⟨r.1,r.2⟩

theorem first {x y : Point} (a : x.r = y.r) (b : x.p = y.p) : x = y := by
  cases x;cases y;simp_all

@[simp] theorem atQ (f : Line) (q : Node) :
    f.atP (ofQ q) = (f.test q:ℝ) := by simp [ofQ,Line.atP,Line.test]

theorem meet {f g : Line} (x : Point) (d : f.det g ≠ 0)
    (hf : f.atP x = 0) (hg : g.atP x = 0) :
    ofQ (f.meet g) = x := by
  have n : (f.det g:ℝ) ≠ 0 := by exact_mod_cast d
  unfold Line.atP at hf hg
  apply first
  · change (((f.b*g.c - g.b*f.c) / f.det g:ℚ):ℝ) = x.r
    rw [Rat.cast_div,div_eq_iff n]
    unfold Line.det
    push_cast
    linear_combination -(g.b:ℝ) * hf + (f.b:ℝ) * hg
  · change (((g.a*f.c - f.a*g.c) / f.det g:ℚ):ℝ) = x.p
    rw [Rat.cast_div,div_eq_iff n]
    unfold Line.det
    push_cast
    linear_combination (g.a:ℝ) * hf - (f.a:ℝ) * hg
end Point

def vertices (lines : List Line) (V : List Node) (l u : ℚ) : Bool :=
  lines.all fun f => lines.all fun g =>
    let v := f.meet g
    decide (f.det g = 0 ∨ v.1 < 0 ∨ 1 < v.1 ∨ v.2 < l ∨ u < v.2 ∨ v ∈ V)

def node (V : List Node) (i : ℕ) : Node := (V[i]?).getD (0,0)
theorem covered {L : List Line} {V : List Node} {l u : ℚ} (h : vertices L V l u)
    {x : Point} (m : Inside l u x) (c : Corner L.toFinset x) :
    ∃ i < V.length, Point.ofQ (node V i) = x := by
  obtain ⟨f,hf,g,hg,d,a,b⟩ := c
  have h0 := List.all_eq_true.mp (List.all_eq_true.mp h f (List.mem_toFinset.mp hf)) g
    (List.mem_toFinset.mp hg)
  have hm := Point.meet x d a b
  rw [← hm] at m
  have good : 0 ≤ (f.meet g).1 ∧ (f.meet g).1 ≤ 1 ∧ l ≤ (f.meet g).2 ∧ (f.meet g).2 ≤ u := by
    simp only [Inside,Point.ofQ] at m
    exact_mod_cast m
  simp only [decide_eq_true_eq,d,not_lt.mpr good.1,not_lt.mpr good.2.1,
    not_lt.mpr good.2.2.1,not_lt.mpr good.2.2.2,false_or] at h0
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h0
  exact ⟨i,hi,by simpa only [node,List.getElem?_eq_getElem hi,Option.getD_some,e] using hm⟩

def Flat (H : Finset Line) (x : Point) (f : Point → ℝ) :=
  ∀ y z t, Side H x y → Side H x z → 0 ≤ t → t ≤ 1 →
    f (y.between z t) = t*f y + (1-t)*f z

def total (V : List Node) (w : ℕ → ℝ) (f : Point → ℝ) :=
  ∑ i ∈ range V.length, w i * f (Point.ofQ (node V i))

structure Mix (H : Finset Line) (V : List Node) (x y : Point) (w : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  same : ∀ i < V.length, w i ≠ 0 → Side H x (Point.ofQ (node V i))
  sum : ∀ f, Flat H x f → total V w f = f y

namespace Mix
variable {H : Finset Line} {V : List Node} {x y z : Point} {v w : ℕ → ℝ}

theorem point {i : ℕ} (hi : i < V.length) (e : Point.ofQ (node V i) = y)
    (h : Side H x y) : Mix H V x y (fun j => if i=j then 1 else 0) := by
  refine ⟨fun j => by split <;> norm_num,?_,?_⟩
  · intro j _ nz
    have : i=j := by simpa using nz
    subst j; rwa [e]
  · intro f _;simp [total,ite_mul,hi,e]

theorem combo (a : Mix H V x y v) (b : Mix H V x z w)
    (ay : Side H x y) (bz : Side H x z) {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ 1) :
    Mix H V x (y.between z t) (fun i => t*v i+(1-t)*w i) := by
  refine ⟨fun i => add_nonneg (mul_nonneg ht (a.nn _))
    (mul_nonneg (sub_nonneg.mpr lt) (b.nn _)),?_,?_⟩
  · intro i hi nz
    by_cases n : v i = 0
    · exact b.same i hi (fun h => nz (by simp [n,h]))
    · exact a.same i hi n
  · intro f hf
    rw [hf y z t ay bz ht lt,←a.sum _ hf,←b.sum _ hf]
    simp only [total,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem exists_mix {L : List Line} {l u : ℚ} (box : Frame L.toFinset l u)
    (checked : vertices L V l u) (m : Inside l u x) :
    ∃ w, Mix L.toFinset V x x w := by
  let G := fun y => Side L.toFinset x y ∧ ∃ w, Mix L.toFinset V x y w
  suffices G x from this.2
  apply box.generate m
  · intro y h ym co
    obtain ⟨i,hi,e⟩ := covered checked ym co
    exact ⟨h,_,point hi e h⟩
  · rintro y z t ht lt ⟨hy,v,a⟩ ⟨hz,w,b⟩
    refine ⟨?_,_,a.combo b hy hz ht lt⟩
    intro f hf
    rw [Line.middle]
    exact ⟨fun p => add_nonneg (mul_nonneg ht ((hy f hf).1 p))
      (mul_nonneg (sub_nonneg.mpr lt) ((hz f hf).1 p)),
      fun p => add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht ((hy f hf).2 p))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lt) ((hz f hf).2 p))⟩

end Mix
end
end DD.Tile
