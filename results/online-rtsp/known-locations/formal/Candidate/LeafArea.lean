import Candidate.Offered
import Candidate.Separation
namespace OnlineRTSP.Deterministic

def boost (q : Target) :=
  if q.price=0 then 1 else 1+(1-3/2*proportion q)/penalty q

def kappa (q : Target) :=
  if q.price=0 then 0 else
    proportion q*(penalty q-3/2+3/2*proportion q)/(1-3/2*proportion q)

def Cell.wing (c : Cell) : Wing :=
  ⟨scaled c.span.lo c.span.den,scaled c.span.hi c.span.den,
    1-basis c.target-3/2*proportion c.target,boost c.target,proportion c.target,
    kappa c.target,(c.target.price == 0 && c.target.trial != 0)⟩

def Cell.area (c : Cell) (sigma A : Rat) : Area :=
  let mode := (modeAt sigma A c.target.mode).1
  ⟨c.wing,c.frame,aStrip mode,sStrip mode⟩

theorem Tree.cells_valid {w : Nat} {t : Tree} {s : Span} {b : Simplex}
    (valid : t.valid w s = true) {c : Cell} (h : c ∈ t.boxes s b) :
    ParamsOK w c.span.hi c.span.den c.target = true := by
  induction t generalizing s b with
  | leaf p =>
    rw [Tree.boxes,List.mem_singleton] at h
    subst c;exact valid
  | time l r ih jh =>
    rw [Tree.boxes,List.mem_append] at h
    rw [Tree.valid,Bool.and_eq_true] at valid
    rcases h with h|h
    · exact ih valid.1 h
    · exact jh valid.2 h
  | edge i j l r ih jh =>
    rw [Tree.boxes,List.mem_append] at h
    rw [Tree.valid,Bool.and_eq_true,Bool.and_eq_true] at valid
    rcases h with h|h
    · exact ih valid.1.2 h
    · exact jh valid.2 h

theorem penalty_pos {q : Target} (h : q.price≠0) : 0 < penalty q := by
  have u := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero h)
  unfold penalty;grind

theorem div_nn {b x : Rat} (h : 0 < b) (n : 0 ≤ x) : 0 ≤ x/b := by
  apply Rat.le_of_mul_le_mul_right _ h
  rw [Rat.div_mul_cancel (Rat.ne_of_gt h)]
  grind

theorem rate_facts {w : Nat} {x : Rat} {q : Target} (h : AllowedTarget w x q) :
    0 < boost q ∧ 0 ≤ kappa q := by
  obtain ⟨a,b,_,_,_,p,_⟩ := h
  by_cases eq : q.price=0
  · simp only [boost,kappa,eq,ite_true];grind
  · simp only [boost,kappa,eq,ite_false]
    have pos := penalty_pos eq
    have d : 0 < 1-3/2*proportion q := by grind
    have u := div_nn pos (Rat.le_of_lt d)
    refine ⟨by grind,div_nn d (Rat.mul_nonneg a ?_)⟩
    grind

theorem Cell.ok {c : Cell} {w : Nat} (pos : 0 < c.span.den)
    (bound : ParamsOK w c.span.hi c.span.den c.target = true) :
    c.wing.Ok := by
  have h := params_sound pos bound Rat.le_refl
  obtain ⟨e,k⟩ := rate_facts h
  obtain ⟨l,u,_,_,t,_,_⟩ := h
  simp only [Wing.Ok,wing,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  refine ⟨by grind,e,l,by grind,k,?_⟩
  intro a
  simp [boost,a.1]

def control (x y sigma L A r d : Rat) (dec m : Point) : Status :=
  ⟨x,y,sigma,quad (L-A) A r d,dec,m⟩

/-- These are precisely the constraints in (48) with the reduced y convention
    and nonnegative sigma. Level decreases relative to 3 m_i / 2 can split
    arbitrarily across the four batch debits. -/
def PreControl (c : Cell) (x y sigma L A r d : Rat) (dec : Point) :=
  0 ≤ y ∧ y ≤ x ∧ (c.wing.openY = false → y=0) ∧ 0 ≤ sigma ∧ 0 ≤ A ∧ A ≤ L ∧
  0 ≤ r ∧ 0 ≤ d ∧
  c.wing.need x y ≤ (L-A)+kappa c.target*A+(1-proportion c.target)*r+proportion c.target*d ∧
  (∀ i, 0 ≤ dec i) ∧ total dec=L

theorem Cell.fit {w : Nat} {x y sigma L A r d : Rat} {dec m : Point} {c : Cell}
    {rho : Point} {scope : List Cell}
    (valid : ParamsOK w c.span.hi c.span.den c.target = true)
    (sel : Certification w x m scope (c,rho))
    (ic : PreControl c x y sigma L A r d dec) :
    (c.area sigma A).Proper ∧
      (c.area sigma A).admits (control x y sigma L A r d dec m) := by
  obtain ⟨_,⟨pos,l,h⟩,tar,weights,ex⟩ := sel
  obtain ⟨ny,by',ey,ns,na,la,nr,nd,p,nn,sum⟩ := ic
  have use := (modeAt_sound tar.2.2.2.2.2.2 sigma A).1
  obtain ⟨am,sm,k⟩ := inside_strips use na ns
  refine ⟨⟨Cell.ok pos valid,?_⟩,⟨l,h,ny,by',ey⟩,?_,?_,am,sm,nn,?_,rho,weights,ex⟩
  · intro q
    change kappa c.target = 0
    have ke : c.target.price=0 := k q
    simp [kappa,ke]
  · intro i
    rcases choices i with rfl|rfl|rfl|rfl <;> simp only [control,qa,qb,qc,qd] <;> grind
  · change c.wing.need x y ≤ dot c.wing.factor (quad (L-A) A r d)
    simp only [Wing.factor,dot,qa,qb,qc,qd]
    change _ ≤ 1*(L-A)+kappa c.target*A+(1-proportion c.target)*r+proportion c.target*d
    grind
  · simp only [control,qa,qb];grind

end OnlineRTSP.Deterministic
