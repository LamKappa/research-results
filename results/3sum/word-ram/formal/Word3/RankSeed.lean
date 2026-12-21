import Word3.RankKick

/-! Initialization executes A, B and C on the blank prefix, preserving
the same arrays and charging all three calls. At the transition to the
tail, only B has to be replaced by the initial return score. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition ScanRam DotRam
variable {p k s w r a b j n : ℕ} [hp : Fact p.Prime] {J : Job p k}
variable {m u v I source : Store} {e : Evaluation}

def save (prog : Code) (slot : ℕ) : Code := .seq prog (.atom (.copy slot 0))

theorem score.save_run (reg : J.Regions s w) (fit : Word3.Ram.Fits w m)
    (h : J.score I r s w e j n m) (slot : ℕ) (hl : 11 ≤ slot) (hu : slot < 14) :
    ∃ out t, Run I r s w (save e.code slot) m out t ∧ t ≤ e.price j + 17 ∧
      out slot = n ∧ J.locked m out ∧ ∀ i, 5 ≤ i → i < 14 → i ≠ slot → out i = m i := by
  have ord := reg.order
  obtain ⟨u,t,rr,ct,read,pres,keep⟩ := h
  have bound := rr.safe fit 0
  rw [read] at bound
  have wr : Run I r s w (.atom (.copy slot 0)) u (set u slot n) 16 :=
    atom_value (i := .copy slot 0) (z := n) (by simp [Instr.access];omega) read bound
  refine ⟨_,_,.seq rr wr,by omega,set_same _ _ _,?_,fun i hi hh he =>
    (set_ne _ _ he).trans (pres _ hi hh)⟩
  exact fun i hi => (set_ne _ _ (by unfold static at hi;omega)).trans (keep _ hi)

def seed (p k : ℕ) [Fact p.Prime] (C : Code) : Code :=
  Raw.next (.const 6 0) <|
    .seq (save (collisionCode p) 11) <|
    .seq (save (BinData.bucketCodeAll p k) 12) (save C 13)

def seedTicks (J : Job p k) (C : Evaluation) :=
  (first p J.n).price 0 + (second p k J.n J.dim).price 0 + C.price 0 + 70

def blankPlan (J : Job p k) := Plan.empty p J.dim

def CachedB (J : Job p k) (P : Plan p J.dim a b) (m : Store) : Prop :=
  Cached m (J.D.collision P) (J.D.bucket P k) (J.D.cert P k)

def CachedP (J : Job p k) (P : Plan p J.dim a b) (y : ℕ) (m : Store) : Prop :=
  Cached m (J.D.collision P) y (J.D.cert P k)

def Baseline (J : Job p k) (source I : Store) (r s w : ℕ) (C : Evaluation) : Prop :=
  ∀ m, J.unchanged source m → J.State 0 0 J.blankPlan m → m (header k+12) = 0 → m 6 = 0 →
    Word3.Ram.Fits w m → J.score I r s w C 0 (J.D.cert J.blankPlan k) m

theorem seed_run (valid : J.Valid) (fit : J.Amount s w)
    (state : J.State 0 0 J.blankPlan m) (phase : m (header k+12) = 0)
    (prior : J.unchanged source m) (hm : Word3.Ram.Fits w m) (base : J.Baseline source I r s w e) :
    ∃ out t, Run I r s w (seed p k e.code) m out t ∧ t ≤ J.seedTicks e ∧
      J.locked m out ∧ J.CachedB J.blankPlan out := by
  have reg := fit.toFits.regions valid
  have ord := reg.order
  let u := set m 6 0
  have ru : Run I r s w (.atom (.const 6 0)) m u 16 :=
    atom_value (i := .const 6 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have fu : J.locked m u := fun i hi => set_ne _ _ (by unfold static at hi;omega)
  have hu := ru.safe hm
  have m6 : u 6 = ↑(0:ℕ) := by simp [u]
  have ref := same_refines (J := J) J.blankPlan
  have rA := first_run I r valid fit (fu.state valid reg state) m6 J.first_in ref
  obtain ⟨x,ta,ra,ca,ha,fa,pa⟩ := rA.save_run reg hu 11 (by decide) (by decide)
  have hx := ra.safe hu
  have fx := fu.trans fa
  have x6 := (pa 6 (by decide) (by decide) (by decide)).trans m6
  have rB := second_run I r valid fit (fx.state valid reg state) x6 J.first_in ref
  obtain ⟨y,tb,rb,cb,hb,fb,pb⟩ := rB.save_run reg hx 12 (by decide) (by decide)
  have hy := rb.safe hx
  have fy := fx.trans fb
  have y6 := (pb 6 (by decide) (by decide) (by decide)).trans x6
  have rC := base y (prior.trans (fy.control reg).1) (fy.state valid reg state) (((fy.control reg).2 _ (Or.inl rfl)).trans phase)
    (by simpa using y6) hy
  obtain ⟨z,tc,rc,cc,hc,fc,pc⟩ := rC.save_run reg hy 13 (by decide) (by decide)
  refine ⟨_,_,.seq ru (.seq ra (.seq rb rc)),by unfold seedTicks;omega,fy.trans fc,?_,
    (pc 12 (by decide) (by decide) (by decide)).trans hb,hc⟩
  exact (pc 11 (by decide) (by decide) (by decide)).trans
    ((pb 11 (by decide) (by decide) (by decide)).trans ha)

end Word3.Rank.Deploy.Job
