import Candidate.Batches

namespace OnlineRTSP.Deterministic
abbrev Index := Fin 4
abbrev Four (α : Type) := Index → α
abbrev Point := Four Rat
abbrev Simplex := Four Point

def quad {α : Type} (a b c d : α) : Four α := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

@[simp] theorem qa {α : Type} (a b c d : α) : quad a b c d 0 = a := rfl
@[simp] theorem qb {α : Type} (a b c d : α) : quad a b c d 1 = b := rfl
@[simp] theorem qc {α : Type} (a b c d : α) : quad a b c d 2 = c := rfl
@[simp] theorem qd {α : Type} (a b c d : α) : quad a b c d 3 = d := rfl

theorem choices (i : Index) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have h : i.val < 4 := i.isLt
  have k : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases k with h|h|h|h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (Fin.ext h)))

theorem ext {α : Type} {a b : Four α} (x : a 0 = b 0) (y : a 1 = b 1)
    (z : a 2 = b 2) (w : a 3 = b 3) : a=b := by
  funext i
  rcases choices i with rfl|rfl|rfl|rfl <;> assumption

def total (m : Point) := m 0+m 1+m 2+m 3
def dot (m v : Point) := m 0*v 0+m 1*v 1+m 2*v 2+m 3*v 3
def mix (m : Point) (s : Simplex) : Point := fun j => dot m (fun i => s i j)
def Weights (m : Point) : Prop := (∀ i, 0 ≤ m i) ∧ total m = 1
def Ordered (m : Point) : Prop := m 3 ≥ 0 ∧ m 2 ≥ m 3 ∧ m 1 ≥ m 2 ∧ m 0 ≥ m 1 ∧ total m = 1

def b7 : Point := quad (2/7) (2/7) (2/7) (1/7)
def b6 : Point := quad (1/3) (1/3) (1/6) (1/6)
def b5 : Point := quad (2/5) (1/5) (1/5) (1/5)
def b4 : Point := quad (1/4) (1/4) (1/4) (1/4)
def b3 : Point := quad (1/3) (1/3) (1/3) 0
def b2 : Point := quad (1/2) (1/2) 0 0
def b1 : Point := quad 1 0 0 0
def roots : Four Simplex :=
  quad (quad b4 b7 b6 b5) (quad b7 b6 b5 b1) (quad b7 b6 b2 b1) (quad b7 b3 b2 b1)

def active (m : Point) : Index :=
  if m 0 ≤ 2*m 3 then 0 else if m 1 ≤ 2*m 3 then 1 else if m 2 ≤ 2*m 3 then 2 else 3

def coordinates (m : Point) : Four Point :=
  let a := m 0
  let b := m 1
  let c := m 2
  let d := m 3
  quad (quad (4*(2*d-a)) (7*(c-d)) (6*(b-c)) (5*(a-b)))
       (quad (7*(c-d)) (6*(b-c)) (5*(2*d-b)) (a-2*d))
       (quad (7*(c-d)) (6*(2*d-c)) (2*(b-2*d)) (a-b))
       (quad (7*d) (3*(c-2*d)) (2*(b-c)) (a-b))

theorem coordinates_exact (m : Point) (i : Index) : mix (coordinates m i) (roots i) = m := by
  apply ext <;> rcases choices i with rfl|rfl|rfl|rfl <;>
    simp only [mix,coordinates,dot,roots,b7,b6,b5,b4,b3,b2,b1,qa,qb,qc,qd] <;> grind

theorem coordinates_total (m : Point) (i : Index) : total (coordinates m i) = total m := by
  rcases choices i with rfl|rfl|rfl|rfl <;>
    simp only [total,coordinates,qa,qb,qc,qd] <;> grind

theorem coordinates_weights {m : Point} (h : Ordered m) :
    Weights (coordinates m (active m)) := by
  obtain ⟨d,c,b,a,t⟩ := h
  refine ⟨?_,(coordinates_total ..).trans t⟩
  intro j
  rcases choices j with rfl|rfl|rfl|rfl <;>
    unfold active <;> split <;> try split <;> try split
  all_goals simp only [coordinates,qa,qb,qc,qd] <;> grind

theorem strict_heavy {m : Point} (h : Ordered m) (i : Index) :
    i < active m ↔ 2*m 3 < m i := by
  obtain ⟨d,c,b,a,t⟩ := h
  rcases choices i with rfl|rfl|rfl|rfl <;> unfold active <;> grind

def put {α : Type} (v : Four α) (i : Index) (u : α) : Four α :=
  fun j => if j=i then u else v j

theorem total_put (v : Point) (i : Index) (u : Rat) :
    total (put v i u) = total v + u - v i := by
  rcases choices i with rfl|rfl|rfl|rfl <;> simp [total,put] <;> grind

theorem dot_put (w v : Point) (i : Index) (u : Rat) :
    dot w (put v i u) = dot w v + w i*(u-v i) := by
  rcases choices i with rfl|rfl|rfl|rfl <;> simp [dot,put] <;> grind

theorem dot_swap (w v : Point) : dot w v = dot v w := by unfold dot;grind

def bisect (s : Simplex) (i j : Index) : Simplex :=
  put s i (fun k => (s i k + s j k)/2)
def changeBasis (w : Point) (i j : Index) : Point :=
  put (put w i (2*w i)) j (w j-w i)

theorem change_weights {w : Point} {i j : Index} (d : i ≠ j) (p : Weights w)
    (l : w i ≤ w j) : Weights (changeBasis w i j) := by
  obtain ⟨a,b⟩ := p
  have c := a i
  constructor
  · intro k; have := a k;unfold changeBasis put;grind
  · rw [changeBasis,total_put,total_put]
    have : j ≠ i := Ne.symm d
    unfold put;grind

theorem preserved (s : Simplex) (w : Point) {i j : Index} (h : i ≠ j) :
    mix (changeBasis w i j) (bisect s i j) = mix w s := by
  funext k
  let old : Point := fun a => s a k
  have e : (fun a => bisect s i j a k) = put old i ((old i+old j)/2) := by
    funext a;by_cases t : a=i <;>simp [old,bisect,put,t]
  change dot (changeBasis w i j) (fun a => bisect s i j a k) = dot w old
  rw [e,dot_put,dot_swap,changeBasis,dot_put,dot_put,dot_swap old w]
  have : j ≠ i := Ne.symm h
  simp [put,h,this]
  grind

end OnlineRTSP.Deterministic
