import RealT4.Bridge

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered RealT4.Probability

def trim (r : Window) (f : Bool) (e : Mark) : Window :=
  if f then (r.1,e,r.2.2) else (r.1,r.2.1,e)

variable {g : Grid} {a b : Axis} {r : Window} {e : Mark} {h : ℕ}

theorem trim_ok (v : OK g a r) (f : Bool) (he : Certified g a r.1 e) :
    OK g a (trim r f e) := by
  cases f
  · exact ⟨v.geom,v.left,he⟩
  · exact ⟨v.geom,he,v.right⟩

theorem trimmed (g : Grid) (r : Window) (e : Mark) (f : Bool)
    (hl : lower g r < coordinate g r.1 e) (hu : coordinate g r.1 e < upper g r) :
    members g (trim r f e) =
      (members g r).filter (fun p => decide (sign f (coordinate g r.1 e) < sign f (val g r p))) := by
  unfold members
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq]
  unfold lower upper val at *
  cases f <;> simp [trim,sign] <;> grind

theorem trim_count (g : Grid) (r : Window) (e : Mark) (f : Bool)
    (hl : lower g r < coordinate g r.1 e) (hu : coordinate g r.1 e < upper g r) :
    count g (trim r f e) = tail g r f (coordinate g r.1 e) := by
  rw [count,trimmed _ _ _ f hl hu,tail,List.countP_eq_length_filter]

abbrev Job := Item × Window
def solved (g : Grid) (q : Job) :=
  val g q.2 q.2.2.1.1 = q.1.1
def alive (g : Grid) (q : Job) :=
  (count g q.2=0 ∧ solved g q) ∨ ∃ z ∈ members g q.2, val g q.2 z=q.1.1

def progress (g : Grid) (a : Axis) (q z : Job) :=
  z.1=q.1 ∧ z.2.1=q.2.1 ∧ OK g a z.2 ∧ (alive g q → alive g z)

def update (g : Grid) (q : Job) (e : Mark) : Job :=
  let z := coordinate g q.2.1 e
  if z<q.1.1 then (q.1,trim q.2 true e)
  else if q.1.1<z then (q.1,trim q.2 false e)
  else if e.2.1.1 then (q.1,trim q.2 false e) else (q.1,q.2.1,e,e)

def choice (h : ℕ) (g : Grid) (a b : Axis) (r : Window) :=
  let t := threshold g a b r
  splitPoint h g a r (heavy h g a r t) t

def step (h : ℕ) (g : Grid) (a b : Axis) (q : Job) :=
  if count g q.2=0 then q else update g q (choice h g a b q.2)

def shrinks (P Q : ℕ) := Q ≤ P ∧ P ≤ factor*(P-Q)

theorem zero_width (g : Grid) (p : Pt) (e : Mark) : count g (p,e,e)=0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q h
  exact lt_irrefl _ ((member.mp h).2.1.trans (member.mp h).2.2)

theorem shrink_tail (hb : balanced g r (coordinate g r.1 e))
    (hp : 0 < count g r) (f : Bool) :
    shrinks (count g r) (count g (trim r f e)) := by
  obtain ⟨hl,hu⟩ := balanced_inside hp hb
  rw [trim_count g r e f hl hu]
  exact ⟨tail_total _ _ _ _,le_of_not_gt (hb _)⟩

variable {q : Job}
theorem update_ok (v : OK g a q.2) (hp : 0<count g q.2) (hs : Split g a q.2 e) :
    progress g a q (update g q e) ∧ shrinks (count g q.2) (count g (update g q e).2) := by
  have mono := shrink_tail hs.both hp
  unfold update
  dsimp only
  split <;> rename_i h₀
  · refine ⟨⟨rfl,rfl,trim_ok v true hs.good,?_⟩,mono true⟩
    rintro (⟨he,_⟩|⟨z,hz,e⟩)
    · omega
    · obtain ⟨ho,_,hu⟩ := member.mp hz
      exact Or.inr ⟨z,member.mpr ⟨ho,h₀.trans_eq e.symm,hu⟩,e⟩
  · split <;> rename_i h₁
    · refine ⟨⟨rfl,rfl,trim_ok v false hs.good,?_⟩,mono false⟩
      rintro (⟨he,_⟩|⟨z,hz,e⟩)
      · omega
      · obtain ⟨ho,hl,_⟩ := member.mp hz
        exact Or.inr ⟨z,member.mpr ⟨ho,hl,e.trans_lt h₁⟩,e⟩
    · have he := le_antisymm (le_of_not_gt h₁) (le_of_not_gt h₀)
      split <;> rename_i ghost
      · refine ⟨⟨rfl,rfl,trim_ok v false hs.good,?_⟩,mono false⟩
        rintro (⟨hh,_⟩|⟨z,hz,eq⟩)
        · omega
        · exact (hs.gap ghost z (within hz) (eq.trans he.symm)).elim
      · have hval := hs.origin (Bool.eq_false_iff.mpr ghost)
        refine ⟨⟨rfl,rfl,⟨v.geom,hs.good,hs.good⟩,
          fun _ => Or.inl ⟨zero_width _ _ _,hval.symm.trans he⟩⟩,?_⟩
        change shrinks (count g q.2) (count g (q.2.1,e,e))
        rw [zero_width,shrinks,factor]
        omega

theorem choice_ok (v : OK g a r) (hb : Book (arms g a) b) (cap : area g < 2^h)
    (hp : 0 < count g r) : Split g a r (choice h g a b r) :=
  split_ok v (choose_scale v hb hp) cap

theorem step_ok (v : OK g a q.2) (hb : Book (arms g a) b) (cap : area g < 2^h) :
    progress g a q (step h g a b q) ∧ shrinks (count g q.2) (count g (step h g a b q).2) := by
  rw [step]
  split
  · rename_i he
    exact ⟨⟨rfl,rfl,v,id⟩,by simp [shrinks,he]⟩
  · rename_i he
    have hp := Nat.pos_of_ne_zero he
    exact update_ok v hp (choice_ok v hb cap hp)

end RealT4.Det
