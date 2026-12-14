import ST.Expenses
/-! The local protocol makes its requests before the exterior is known.
Every permissible response, including both alternatives, is paid for. -/
namespace ST
open KSum Deal Local

variable {I R M V : Type} [DecidableEq I] {g g' : LiveSet V I} {s : Sheet V R}
    {D F : Finset I} {u : Mode I R} {m : Family I R M} {r : R} {out : M → Outcome}
    {c : R → ℝ}

def Order (g : LiveSet V I) (F : Finset I) (u : Mode I R) (p : Instruction) :=
  ∀ o, fits p o → Allowed (u.flags (g.used \ F)) o ∧ (NeedsE o → u.id .e ∈ g.used)

def CanPay (s : Sheet V R) (g : LiveSet V I) (D : Finset I) (u : Mode I R)
    (c : R → ℝ) (o : Outcome) :=
  let v := u.entries s g c
  let r := u.flags D
  (o = .plain ∧ (r.count = 0 ∨ ¬0 < f u.d v)) ∨
    (0 < f u.d v ∧ 0 < r.count ∧ ∃ x, possible r o x ∧ need u.d v r ≤ benefit v x)

theorem Mode.Valid.has_e (a : Mode.Valid s g u) (h : 0 < u.entries s g c .u) :
    u.id .e ∈ g.used := by
  by_contra k
  have z : u.entries s g c .u = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have e := (a.data r hr).2.2.2.2.2
    have n : u.lane r ≠ .u := fun eq => k (e (.inr eq))
    have z : ∀ j : Lane, j≠.u → Lane.unit u.d (pop s g r) (u.floor r) j .u = 0 := by
      intro j; cases j <;> simp [Lane.unit]
    simp only [Lane.record,z _ n,Rat.cast_zero,zero_mul]
  exact h.ne z.symm

theorem Mode.Valid.request (a : Mode.Valid s g u) (hc : ∀ r ∈ s.rows, 0 ≤ c r) (F : Finset I) :
    ∃ p, Order g F u p ∧
      ∀ o, fits p o → CanPay s g (g.used \ F) u c o := by
  let v := u.entries s g c
  let r := u.flags (g.used \ F)
  by_cases k : 0 < f u.d v ∧ 0 < r.count
  · have act := (a.books hc).live (show 0<u.d by have := a.fee;omega) k.1
    obtain ⟨i,ok,t⟩ := act.plan r k.2
    refine ⟨i,?_,fun o ho => .inr ⟨k.1,k.2,t o ho⟩⟩
    intro o ho
    cases i with
    | none =>
      change o = .plain at ho
      subst o; exact ⟨trivial,False.elim⟩
    | swap =>
      change o = .restoreC ∨ o = .restoreE at ho
      rcases ho with rfl|rfl <;> exact ⟨ok,False.elim⟩
    | slip =>
      change o = .slide at ho
      subst o;exact ⟨ok,False.elim⟩
    | pivot =>
      change o = .back ∨ o = .remap at ho
      rcases ho with rfl|rfl <;> exact ⟨ok.1,fun _ => a.has_e ok.2⟩
  refine ⟨.none,?_,?_⟩
  · intro o ho; change o=.plain at ho;subst o
    exact ⟨trivial,False.elim⟩
  intro o ho
  refine Or.inl ⟨ho,?_⟩
  by_cases z : r.count = 0
  · exact .inl z
  exact .inr fun h => k ⟨h,Nat.pos_of_ne_zero z⟩

/-- All bids on a given site, plus the net loss of the discount. -/
noncomputable def tab (s : Sheet V R) (g g' : LiveSet V I) (D : Finset I)
    (u : Mode I R) (c : R → ℝ) :=
  (∑ i ∈ D, u.due s g c i) + u.cutback s g c -
    (if Disjoint D (u.keys ∪ u.guard) then u.cutback s g' c else 0)

theorem Mode.Valid.dead (a : Mode.Valid s g u) (hc : ∀ r ∈ u.area, 0 ≤ c r)
    (g' : LiveSet V I) (p : 0 < u.cutback s g c) (D : Finset I) :
    tab s g g' D u c ≤ need u.d (u.entries s g c) (u.flags D) := by
  have y : 0 ≤ (if Disjoint D (u.keys ∪ u.guard) then u.cutback s g' c else 0) := by
    split
    · exact f_nn ..
    exact le_rfl
  rw [tab,Mode.due_sum a c D p,need]
  have w := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (D ∩ u.guard).card) p.le
  have j := Mode.levy_nn (s:=s) u g hc D
  unfold Mode.cutback at *
  linarith

theorem no_core (a : Mode.Valid s g u) (h : (u.flags D).count = 0) (c : R → ℝ) :
    extraBid u.d (u.entries s g c) (u.flags D) = 0 ∧ Disjoint D u.keys := by
  have eq : D ∩ u.keys = ∅ := Finset.card_eq_zero.mp ((flags_count a.unique D).symm.trans h)
  have dis := Finset.disjoint_iff_inter_eq_empty.mpr eq
  have no (x) : u.id x ∉ D := fun i => Finset.disjoint_left.mp dis i (u.key x)
  refine ⟨?_,dis⟩
  rw [extraBid,h]
  simp [Mode.flags,no]

theorem no_value (h : ¬ 0 < u.cutback s g c) (D : Finset I) (g' : LiveSet V I) :
    tab s g g' D u c ≤ 0 := by
  rw [tab,Mode.due_zero h,zero_add]
  apply sub_nonpos.mpr
  refine le_trans (not_lt.mp h) ?_
  split
  · exact f_nn ..
  exact le_rfl

theorem only_guard (a : Mode.Valid s g u) (hc : ∀ r ∈ u.area, 0 ≤ c r)
    (p : 0 < u.cutback s g c) (zero : (u.flags D).count = 0)
    (fail : ¬ u.stays D) (g' : LiveSet V I) : tab s g g' D u c ≤ 0 := by
  obtain ⟨e,w⟩ := no_core a zero c
  have h : (D ∩ u.guard).Nonempty := by
    by_contra t
    have d := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp t)
    exact fail (Finset.disjoint_union_right.mpr ⟨w,d⟩)
  have m : (1:ℝ) ≤ (D ∩ u.guard).card := by exact_mod_cast Finset.card_pos.mpr h
  unfold Mode.stays at fail
  rw [tab,Mode.due_sum a c D p,e,ite_eq_right fail]
  linarith [le_mul_of_one_le_left p.le m,u.levy_nn (s:=s) g hc D]

end ST
