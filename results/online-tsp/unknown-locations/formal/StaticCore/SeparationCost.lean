import StaticCore.JoinDecision

namespace OnlineRTSP.Cut
open Network Join
variable {V E : Type}

def cost (p : Instance V E) (l : List E) (x : E → Rat) (s : Mask V) :=
  bill l (cross p s) x

def meet (s t : Mask V) : Mask V := fun i => s i && t i
def union (s t : Mask V) : Mask V := fun i => s i || t i
def splits (t : List V) (c : Mask V) := (∃ i ∈ t, c i=true) ∧ ∃ j ∈ t, c j=false
def EvenSet (t : List V) := toggle t (fun _ => true)=false

def Submodular (w : Mask V → Rat) :=
  ∀ s t, w (meet s t)+w (union s t) ≤ w s+w t

def Symmetric (w : Mask V → Rat) := ∀ s, w (neg s)=w s

theorem symmetric_cost (p : Instance V E) (l : List E) (x : E → Rat) : Symmetric (cost p l x) := by
  intro s;rw [cost,flip_cut,cost]

theorem unit_submodular (a b c d : Bool) {x : Rat} (p : 0 ≤ x) :
    (if ((a && c) ^^ (b && d)) then x else 0) +
      (if ((a || c) ^^ (b || d)) then x else 0) ≤
    (if a ^^ b then x else 0) + (if c ^^ d then x else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> grind

theorem submodular_cost (p : Instance V E) {l : List E} {x : E → Rat}
    (nn : ∀ i ∈ l, 0 ≤ x i) : Submodular (cost p l x) := by
  intro s t
  unfold cost bill
  rw [←sumOn_add,←sumOn_add]
  apply sumOn_mono;intro i m
  exact unit_submodular (s (p.ends i).1) (s (p.ends i).2) (t (p.ends i).1) (t (p.ends i).2) (nn i m)

theorem toggle_neg {t : List V} (even : EvenSet t) (s : Mask V) :
    toggle t (neg s)=toggle t s := by
  unfold EvenSet at even
  have h := toggle_xor t s (fun _ => true)
  unfold neg;simpa [even] using h

theorem odd_splits {t : List V} {s : Mask V} (even : EvenSet t) (h : toggle t s=true) :
    splits t s := by
  have w := toggle_witness h
  have e := toggle_witness ((toggle_neg even s).trans h)
  obtain ⟨j,m,d⟩ := e
  exact ⟨w,j,m,by simpa [neg] using d⟩

theorem toggle_side (t : List V) (s : Mask V) :
    toggle (t.filter s) (fun _ => true) = toggle t s := by
  rw [toggle_filter];simp

theorem split_toggle (t : List V) (s x : Mask V) :
    (toggle (t.filter s) x ^^ toggle (t.filter (neg s)) x)=toggle t x := by
  rw [toggle_filter,toggle_filter,←toggle_xor]
  apply toggle_agree
  intro i _
  simp only [neg]
  cases s i <;> cases x i <;> rfl

theorem less_filter {t : List V} {s : Mask V} (h : splits t s) :
    (t.filter s).length < t.length := by
  obtain ⟨_,i,m,q⟩ := h
  have incl : (t.filter s).Sublist t := List.filter_sublist
  apply Nat.lt_of_le_of_ne incl.length_le
  intro e
  have eq := incl.eq_of_length e
  have u : i ∈ t.filter s := by rw [eq];exact m
  have g := (List.mem_filter.mp u).2
  rw [q] at g;contradiction

theorem opposite {t : List V} {s : Mask V} (h : splits t s) : splits t (neg s) := by
  obtain ⟨⟨i,a,b⟩,j,c,d⟩ := h
  exact ⟨⟨j,c,by simp [neg,d]⟩,i,a,by simp [neg,b]⟩

def BestSplit (w : Mask V → Rat) (t : List V) (s : Mask V) :=
  splits t s ∧ ∀ z, splits t z → w s ≤ w z

theorem opposite_best {w : Mask V → Rat} {t : List V} {s : Mask V}
    (sym : Symmetric w) (h : BestSplit w t s) : BestSplit w t (neg s) := by
  rw [BestSplit,sym s];exact ⟨opposite h.1,h.2⟩

def trim (s : Mask V) (outside : V) (candidate : Mask V) :=
  meet s (if candidate outside then neg candidate else candidate)

/-- A minimum separating cut makes it safe to solve both children on
    the original graph. No contracted cut can lose its terminal parity. -/
theorem recover {w : Mask V → Rat} {t : List V} {s b : Mask V}
    (sym : Symmetric w) (sub : Submodular w) (best : BestSplit w t s)
    (even : EvenSet (t.filter s)) {z : V} (mz : z ∈ t) (outside : s z=false)
    (child : toggle (t.filter s) b=true) :
    toggle t (trim s z b)=true ∧ w (trim s z b) ≤ w b := by
  let u := if b z then neg b else b
  have off : u z=false := by cases e : b z <;> simp [u,neg,e]
  have eq : w u=w b := by unfold u;split;exact sym _;rfl
  have ok : toggle (t.filter s) u=true := by
    unfold u;split
    · rw [toggle_neg even,child]
    · exact child
  have sep : splits t (union s u) := by
    obtain ⟨i,m,r⟩ := best.1.1
    exact ⟨⟨i,m,by simp [union,r]⟩,z,mz,by simp [union,off,outside]⟩
  have le := best.2 _ sep
  have q := sub s u
  rw [toggle_filter] at ok
  exact ⟨ok,by change w (meet s u) ≤ _;grind⟩

end OnlineRTSP.Cut
