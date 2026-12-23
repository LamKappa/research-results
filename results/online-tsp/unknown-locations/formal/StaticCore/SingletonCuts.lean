import StaticCore.Kernel
namespace OnlineRTSP.Join
open Network

variable {V E : Type}

theorem equal_when_equal {l : List E} {x y : E → Rat} (m : ∀ e ∈ l, x e ≤ y e)
    (rev : sumOn l y ≤ sumOn l x) : ∀ e ∈ l, x e=y e := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have s : ∀ j ∈ l, x j ≤ y j := fun j p => m j (.tail _ p)
    have q := m i (.head _)
    have p := sumOn_mono _ s
    change y i+sumOn l y ≤ x i+sumOn l x at rev
    intro j u
    rcases List.mem_cons.mp u with rfl|u
    · grind
    · exact ih s (by grind) j u

theorem contained {l : List E} {x : E → Rat} {u v : Mask E}
    (p : ∀ e ∈ l, 0 ≤ x e) (h : ∀ e ∈ l, u e=true → v e=true) :
    bill l u x ≤ bill l v x := by
  apply sumOn_mono
  intro i m
  have a := p i m
  have b := h i m
  unfold chooseOn;grind

theorem equal_mask {l : List E} {x : E → Rat} {u v : Mask E}
    (p : ∀ e ∈ l, 0 < x e) (h : ∀ e ∈ l, u e=true → v e=true)
    (rev : bill l v x ≤ bill l u x) : ∀ e ∈ l, u e=v e := by
  have bound (e) (m : e ∈ l) : chooseOn u x e ≤ chooseOn v x e := by
    have a := p e m
    have b := h e m
    unfold chooseOn;grind
  intro e m
  have a := p e m
  have q := equal_when_equal bound rev e m
  unfold chooseOn at q;grind

variable [DecidableEq V] {p : Instance V E} {l : List E} {x : E → Rat}

def oddVertex (p : Instance V E) (v : V) := rhs p (point v)
def atVertex (p : Instance V E) (v : V) := cross p (point v)
def tightVertex (p : Instance V E) (l : List E) (x : E → Rat) (v : V) :=
  oddVertex p v && decide (bill l (atVertex p v) x=1)
def binding (p : Instance V E) (l : List E) (x : E → Rat) (vs : List V) :=
  vs.filter (tightVertex p l x)

theorem tight_at {v : V} : tightVertex p l x v=true ↔ Tight p l x (point v) := by
  unfold tightVertex Tight oddVertex atVertex
  rw [Bool.and_eq_true]
  exact and_congr_right (fun _ => decide_eq_true_iff)

theorem in_binding {v : V} {vs : List V} :
    v ∈ binding p l x vs ↔ v ∈ vs ∧ Tight p l x (point v) := by
  simp only [binding,List.mem_filter,tight_at]

theorem singleton_odd (p : Instance V E) {c : Mask V} (s : rhs p c=true) :
    ∃ i, c i=true ∧ oddVertex p i=true := by
  classical
  have aux (u : List V) (d : Mask V) (h : rhs p d=true)
      (supp : ∀ v ∈ p.target, d v=true → v ∈ u) :
      ∃ i, d i=true ∧ oddVertex p i=true := by
    induction u generalizing d with
    | nil =>
      obtain ⟨v,m,t⟩ := toggle_witness h
      have := supp v m t
      contradiction
    | cons a us ih =>
      cases e : d a with
      | false =>
        exact ih d h (fun i m t =>
          (List.mem_cons.mp (supp i m t)).resolve_left (by intro u;subst i;grind))
      | true =>
        cases k : oddVertex p a with
        | true => exact ⟨a,e,k⟩
        | false =>
          let q := fun v => d v ^^ point a v
          have qa : q a=false := by simp [q,point,e]
          have eq (i) (m : q i=true) : i ≠ a ∧ d i=true := by
            have n : i≠a := by intro x;subst i;grind
            exact ⟨n,by simpa [q,point,n] using m⟩
          have w : rhs p q=true := by
            rw [show q=(fun v => d v ^^ point a v) from rfl,rhs_plus,h]
            unfold oddVertex at k
            rw [k];rfl
          obtain ⟨i,di,v⟩ := ih q w (fun i m t => (List.mem_cons.mp
            (supp i m (eq i t).2)).resolve_left (eq i t).1)
          exact ⟨i,(eq i di).2,v⟩
  exact aux p.target c s (fun _ m _ => m)

def separateVertices (p : Instance V E) (l : List E) (c : Mask V) :=
  ∀ e ∈ l, internal p c e=false

theorem reduces_to_single {c : Mask V} (h : Feasible p l x)
    (positive : ∀ i ∈ l, 0 < x i)
    (s : Tight p l x c) (sep : separateVertices p l c) :
    ∃ v, tightVertex p l x v=true ∧ ∀ e ∈ l, atVertex p v e=cross p c e := by
  obtain ⟨v,k,odd⟩ := singleton_odd p s.1
  have incl (e) (m : e ∈ l) : atVertex p v e=true → cross p c e=true := by
    have q := sep e m;unfold internal at q
    simp only [atVertex,cross,point]
    grind
  have upper := contained h.nn incl
  rw [s.2] at upper
  have lower : 1 ≤ bill l (atVertex p v) x := h.odd _ odd
  refine ⟨v,tight_at.mpr ⟨odd,Rat.le_antisymm upper lower⟩,equal_mask positive incl ?_⟩
  rw [s.2];exact lower

theorem all_single {c : Mask V} (h : Feasible p l x) (positive : ∀ i ∈ l, 0 < x i)
    (s : Tight p l x c) (no : ¬BothSides p l c) :
    ∃ v, tightVertex p l x v=true ∧ ∀ e ∈ l, atVertex p v e=cross p c e := by
  by_cases sep : separateVertices p l c
  · exact reduces_to_single h positive s sep
  have a : ∃ i ∈ l, internal p c i=true := by
    apply Classical.byContradiction
    intro k
    exact sep (fun i m => Bool.eq_false_iff.mpr (fun y => k ⟨i,m,y⟩))
  have b : separateVertices p l (neg c) :=
    fun i m => Bool.eq_false_iff.mpr (fun y => no ⟨a,i,m,y⟩)
  have v : Tight p l x (neg c) :=
    ⟨(even_complement h c).trans s.1,by rw [flip_cut,s.2]⟩
  have t := reduces_to_single h positive v b
  rwa [flip_cut] at t

end OnlineRTSP.Join
