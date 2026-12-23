import Candidate.Partitions

namespace OnlineRTSP.Deterministic
structure Span where
  lo : Nat
  hi : Nat
  den : Nat

def Span.has (s : Span) (x : Rat) :=
  0 < s.den ∧ scaled s.lo s.den ≤ x ∧ x ≤ scaled s.hi s.den

def Span.lower (s : Span) : Span := ⟨2*s.lo,s.lo+s.hi,2*s.den⟩
def Span.upper (s : Span) : Span := ⟨s.lo+s.hi,2*s.hi,2*s.den⟩
def middle (s : Span) := (scaled s.lo s.den + scaled s.hi s.den)/2

theorem scaled_half (a b d : Nat) :
    scaled (a+b) (2*d) = (scaled a d + scaled b d)/2 := by
  simp only [scaled,Rat.natCast_add,Rat.natCast_mul,Rat.div_def,Rat.inv_mul_rev]
  grind

theorem scaled_twice (a d : Nat) : scaled (2*a) (2*d) = scaled a d := by
  rw [Nat.two_mul a,scaled_half]
  grind

theorem on_left {s : Span} {x : Rat} (h : s.has x) (k : x ≤ middle s) :
    s.lower.has x := by
  unfold Span.has Span.lower
  simp only [scaled_half,scaled_twice]
  exact ⟨by have := h.1;omega,h.2.1,k⟩

theorem on_right {s : Span} {x : Rat} (h : s.has x) (k : ¬x ≤ middle s) :
    s.upper.has x := by
  unfold Span.has Span.upper
  simp only [scaled_half,scaled_twice]
  exact ⟨by have := h.1;omega,by unfold middle at k;grind,h.2.2⟩

inductive Tree
  | leaf (p : Target)
  | time (left right : Tree)
  | edge (i j : Index) (left right : Tree)

def Tree.valid (w : Nat) : Tree → Span → Bool
  | .leaf p, s => ParamsOK w s.hi s.den p
  | .time a b, s => a.valid w s.lower && b.valid w s.upper
  | .edge i j a b, s => decide (i ≠ j) && a.valid w s && b.valid w s

structure Cell where
  target : Target
  span : Span
  frame : Simplex

/-- The cells are generated from the same tree as the run-time descent. -/
def Tree.boxes : Tree → Span → Simplex → List Cell
  | .leaf p,s,b => [⟨p,s,b⟩]
  | .time l r,s,b => l.boxes s.lower b ++ r.boxes s.upper b
  | .edge i j l r,s,b =>
      l.boxes s (bisect b i j) ++ r.boxes s (bisect b j i)

def Tree.descend (x : Rat) : Tree → Span → Simplex → Point → Cell × Point
  | .leaf p,s,b,a => (⟨p,s,b⟩,a)
  | .time l r,s,b,a =>
      if x ≤ middle s then l.descend x s.lower b a else r.descend x s.upper b a
  | .edge i j l r,s,b,a =>
      if a i ≤ a j then l.descend x s (bisect b i j) (changeBasis a i j)
      else r.descend x s (bisect b j i) (changeBasis a j i)

def Certification (w : Nat) (x : Rat) (m : Point) (scope : List Cell) (z : Cell × Point) :=
  z.1 ∈ scope ∧ z.1.span.has x ∧ AllowedTarget w x z.1.target ∧
    Weights z.2 ∧ mix z.2 z.1.frame = m

theorem Tree.descend_spec {w : Nat} {t : Tree} {s : Span}
    (valid : t.valid w s = true) {x : Rat} (time : s.has x)
    (b : Simplex) {v : Point} (a : Weights v) :
    Certification w x (mix v b) (t.boxes s b) (t.descend x s b v) := by
  induction t generalizing s b v with
  | leaf p =>
    exact ⟨List.mem_cons_self ..,time,
      params_sound time.1 valid time.2.2,a,rfl⟩
  | time left right il ir =>
    simp only [Tree.valid,Bool.and_eq_true] at valid
    rw [Tree.descend, Tree.boxes]
    split
    · rename_i l
      obtain ⟨mem,h⟩ := il valid.1 (on_left time l) b a
      exact ⟨List.mem_append.mpr (.inl mem),h⟩
    · rename_i l
      obtain ⟨mem,h⟩ := ir valid.2 (on_right time l) b a
      exact ⟨List.mem_append.mpr (.inr mem),h⟩
  | edge i j left right il ir =>
    simp only [Tree.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨d,vl⟩,vr⟩ := valid
    rw [Tree.descend,Tree.boxes]
    split
    · rename_i l
      have step := il vl time (bisect b i j) (change_weights d a l)
      rw [preserved _ _ d] at step
      exact ⟨List.mem_append.mpr (.inl step.1),step.2⟩
    · rename_i l
      have step := ir vr time (bisect b j i) (change_weights (Ne.symm d) a (by grind))
      rw [preserved _ _ (Ne.symm d)] at step
      exact ⟨List.mem_append.mpr (.inr step.1),step.2⟩

structure RootBand where
  lo : Nat
  hi : Nat
  branch : Tree

def RootBand.range (z : RootBand) : Span := ⟨z.lo,z.hi,1⟩
def seriesValid (w : Nat) : Nat → List RootBand → Bool
  | a,[] => a==450
  | a,z::zs => (a==z.lo) && (z.lo < z.hi) && z.branch.valid w z.range &&
      seriesValid w z.hi zs

def startBand (x : Rat) : List RootBand → Option RootBand
  | [] => none
  | z::zs => if x ≤ scaled z.hi 1 then some z else startBand x zs

theorem series_exact {w : Nat} {a : Nat} {zs : List RootBand}
    (cert : seriesValid w a zs = true) {x : Rat} (low : scaled a 1 ≤ x)
    (high : x ≤ scaled 450 1) (nonempty : zs ≠ []) :
    ∃ z, startBand x zs = some z ∧ z ∈ zs ∧ z.range.has x ∧
      z.branch.valid w z.range = true := by
  induction zs generalizing a with
  | nil => contradiction
  | cons z zs ih =>
    simp only [seriesValid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cert
    obtain ⟨⟨⟨ha,_⟩,v⟩,rest⟩ := cert
    rw [startBand]
    split
    · rename_i h
      subst a
      exact ⟨z,rfl,List.mem_cons_self ..,⟨Nat.zero_lt_succ _,low,h⟩,v⟩
    · rename_i h
      have hn : zs ≠ [] := by
        intro e
        rw [e,seriesValid,beq_iff_eq] at rest
        grind
      obtain ⟨u,b,mem,hit,c⟩ := ih rest (by grind) hn
      exact ⟨u,b,.tail _ mem,hit,c⟩

end OnlineRTSP.Deterministic
