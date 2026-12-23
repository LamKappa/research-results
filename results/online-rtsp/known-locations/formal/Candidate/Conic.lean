import Candidate.Strips
namespace OnlineRTSP.Deterministic

/-- The four entries of levels are (L-A,A,r,d). The four entries
    of debits distribute L over the discounted groups. -/
structure Status where
  x : Rat
  y : Rat
  sigma : Rat
  levels : Point
  debits : Point
  masses : Point

def Status.rent (s : Status) := total s.levels+s.sigma

structure Form where
  offset : Rat
  px : Rat
  py : Rat
  clock : Rat
  axis : Point
  debit : Point
  mass : Point

def Form.value (f : Form) (s : Status) :=
  f.offset+f.px*s.x+f.py*s.y+f.clock*s.sigma +
    dot f.axis s.levels + dot f.debit s.debits + dot f.mass s.masses

/-- Subtract one copy of Z per unit of recession movement, also at
    the nonnegative origin offsets. -/
def Form.trim (f : Form) (Z : Rat) : Form :=
  { f with clock := f.clock-Z, axis := fun i => f.axis i-Z }

theorem Form.trim_value (f : Form) (Z : Rat) (s : Status) :
    (f.trim Z).value s = f.value s - Z*s.rent := by
  simp only [trim,value,Status.rent,dot,total]
  grind

def Form.line (f : Form) (j : Index) :=
  quad (f.axis 0+f.debit j) (f.axis 1+f.debit j) (f.axis 2) (f.axis 3)

theorem Form.line_value (f : Form) (j : Index) (s : Point) :
    dot (f.line j) s = dot f.axis s + f.debit j*(s 0+s 1) := by
  unfold line dot
  simp only [qa,qb,qc,qd]
  grind

def increase (s : Point) (a : Rat) := put s 1 (s 1 + a)
def atVertex (x y sigma : Rat) (u : Point) (a : Rat) (j : Index) (m : Point) : Status :=
  ⟨x,y,sigma,increase u a,unitAt j (u 0+u 1+a),m⟩

theorem Form.corner_value (f : Form) (x y sigma : Rat) (u : Point) (a : Rat)
    (j : Index) (m : Point) :
    f.value (atVertex x y sigma u a j m) =
      f.offset+f.px*x+f.py*y+f.clock*sigma +
      dot (f.line j) u + f.line j 1*a + dot f.mass m := by
  rw [line_value]
  simp only [atVertex,value,dot_unit,increase,dot_put,line,qb]
  grind

structure Area where
  wing : Wing
  space : Simplex
  avail : Strip
  slack : Strip

def Area.Proper (g : Area) :=
  g.wing.Ok ∧ (g.avail ≠ .all → g.wing.k=0)

def Area.admits (g : Area) (s : Status) :=
  g.wing.legal s.x s.y ∧
  (∀ i, 0 ≤ s.levels i) ∧ g.wing.need s.x s.y ≤ dot g.wing.factor s.levels ∧
  g.avail.contains (2/100) (s.levels 1) ∧ g.slack.contains (12/1000) s.sigma ∧
  (∀ i, 0 ≤ s.debits i) ∧ total s.debits = s.levels 0+s.levels 1 ∧
  ∃ w, Weights w ∧ mix w g.space = s.masses

def Area.finite (g : Area) (s : Status) :=
  ∃ x y sigma u a j i, g.wing.extreme x y u ∧
    g.avail.bases (2/100) a ∧ g.slack.bases (12/1000) sigma ∧
    s = atVertex x y sigma u a j (g.space i)

def Form.directions (f : Form) (g : Area) (Z : Rat) :=
  f.axis 2 ≤ Z ∧ f.axis 3 ≤ Z ∧ (g.slack ≠ .early → f.clock ≤ Z) ∧
  ∀ j, f.axis 0+f.debit j ≤ Z ∧ (g.avail ≠ .early → f.axis 1+f.debit j ≤ Z)

theorem Form.lines_nonpos {f : Form} {g : Area} {Z : Rat}
    (h : f.directions g Z) (j i : Index) (used : i≠1 ∨ g.avail ≠ .early) :
    (f.trim Z).line j i ≤ 0 := by
  obtain ⟨r,d,_,b⟩ := h
  have ⟨p,q⟩ := b j
  rcases choices i with rfl|rfl|rfl|rfl <;>
    simp only [trim,line,qa,qb,qc,qd] <;> grind

theorem Area.vertex_nonneg {g : Area} {s : Status}
    (v : g.finite s) : 0 ≤ s.rent := by
  obtain ⟨x,y,sigma,u,a,j,i,vert,base,slack,rfl⟩ := v
  have n := Strip.positive (by grind : (0:Rat) ≤ 2/100) base
  have k := Strip.positive (by grind : (0:Rat) ≤ 12/1000) slack
  have aux : 0 ≤ total u := by
    rcases vert.2 with ⟨_,rfl⟩|⟨c,j,pp,rfl⟩
    · unfold total;grind
    · rw [unitAt,total_put]
      have auxDiv (a b : Rat) (x : 0 < a) (y : 0 < b) : 0 ≤ a/b := by
        apply Rat.le_of_mul_le_mul_right _ y
        rw [Rat.div_mul_cancel (Rat.ne_of_gt y)]
        grind
      have := auxDiv _ _ c pp
      unfold total;grind
  simp only [Status.rent,atVertex,increase,total_put]
  grind

theorem Area.support {g : Area} (ok : g.Proper) {s : Status} (p : g.admits s)
    {f : Form} (d : f.directions g 0) :
    ∃ v, g.finite v ∧ f.value s ≤ f.value v := by
  obtain ⟨leg,nn,amount,win,slack,bd,total,mu,hm,eq⟩ := p
  obtain ⟨i,c⟩ := mix_bound f.mass g.space hm
  rw [eq] at c
  obtain ⟨j,b⟩ := dot_bound f.debit bd
  rw [total] at b
  have sl : ∀ i, (i≠1 ∨ g.avail ≠ .early) → f.line j i ≤ 0 := by
    intro i h
    have u := Form.lines_nonpos d j i h
    rcases choices i with rfl|rfl|rfl|rfl <;>
      simp only [Form.trim,Form.line,qa,qb,qc,qd] at * <;> grind
  obtain ⟨x,y,u,a,v,ba,h⟩ := strip_support ok.1 leg nn amount win ok.2 sl f.px f.py
  obtain ⟨t,st,k⟩ := Strip.support slack d.2.2.1
  refine ⟨_,⟨x,y,t,u,a,j,i,v,ba,st,rfl⟩,?_⟩
  rw [Form.corner_value,Form.value]
  rw [Form.line_value] at h
  grind

theorem Form.trim_dirs {f : Form} {g : Area} {Z : Rat}
    (d : f.directions g Z) : (f.trim Z).directions g 0 := by
  obtain ⟨a,b,c,u⟩ := d
  simp only [directions,trim]
  exact ⟨by grind,by grind,by grind,fun j => by have := u j;grind⟩

/-- Continuous instance of the vertex-and-ray comparison in §10.2.
    There is no assumption that formal residual lengths are nonnegative. -/
theorem Area.control {g : Area} (ok : g.Proper) {s : Status} (p : g.admits s)
    {f : Form} {Z : Rat} (pos : 0 ≤ Z) (d : f.directions g Z) :
    ∃ v, g.finite v ∧ f.value s ≤ f.value v + Z*s.rent := by
  obtain ⟨v,h,u⟩ := support ok p (Form.trim_dirs d)
  rw [Form.trim_value,Form.trim_value] at u
  have r := Rat.mul_nonneg pos (vertex_nonneg h)
  exact ⟨v,h,by grind⟩

end OnlineRTSP.Deterministic
