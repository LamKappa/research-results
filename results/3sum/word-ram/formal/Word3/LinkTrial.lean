import Word3.LinkLaunch

/-! One sparse trial, including both generators, interleaved records,
the two builds, and all right-group visits. The count in word 19 is
increased by the full number of compatible returns. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe.Link
open Ram Trie Finset
open scoped Classical

variable {α F D U K Y : Type} {p d : ℕ} [Fact p.Prime]
    [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y]
    (L : Lanes α (Direct p d) F D Y) (A : Adapter F D U K)
    (τ : Origin d) (g : Name p d)
    (r : Codec (Direct p d × K)) (l : Codec (Entry (Direct p d) F D Y))
    [Fintype U] [DecidableEq α] [DecidableEq K] [DecidableEq U]
    [DecidableEq F] [DecidableEq D] [DecidableEq Y]

variable {dev : Device} {R T : Spec} {m : Store} {M z f : ℕ}
    {req : ℕ → Request α g} {rhs : ℕ → α} {left : ℕ → Ticket α U g}
    {J : Type} {S : Array J} {P : Store → Prop}

structure Kernel where
  makeRight : Code
  makeLeft : Code
  askRight : Code
  askLeft : Code

def Kernel.trial (w : Kernel) :=
  launch w.makeRight w.makeLeft (countPass w.askRight w.askLeft)
def Kernel.correct (w : Kernel) (test : Code) :=
  launch w.makeRight w.makeLeft (fullPass w.askRight w.askLeft (update test))

structure Charges where
  makeRight : ℕ
  makeLeft : ℕ
  askRight : ℕ
  askLeft : ℕ

def Charges.trial (w : Charges) (R T : Spec) (queries visits : ℕ) :=
  launchTime R T w.makeRight w.makeLeft (passTime R T w.askRight w.askLeft queries visits)
def Charges.correct (w : Charges) (R T : Spec) (check queries visits emitted : ℕ) :=
  launchTime R T w.makeRight w.makeLeft
    (fullTime R T w.askRight w.askLeft (check+71) queries visits emitted)

structure Prepared (R T : Spec) (M : ℕ)
    (req : ℕ → Request α g) (rhs : ℕ → α) (left : ℕ → Ticket α U g)
    (P : Store → Prop) (dev : Device) (f : ℕ) (w : Kernel) (cost : Charges) : Prop where
  setup : Setup dev f R T
  context : Local f R.s T.stop P
  tab : Rows R L.right r (offerKey L A) rhs
  ts : Rows T (tickets L g) l (storedKey L A g) left
  order : ((List.range M).map req).Perm (requests L g).toList
  right : ∀ i < R.N, Produce P dev f w.makeRight cost.makeRight i (r.value (offerKey L A (rhs i)))
  ticketsKey : ∀ e < T.N, Produce P dev f w.makeLeft cost.makeLeft e
    (l.value (storedKey L A g (left e)))
  ask : ∀ i < M, Ask P dev f w.askRight cost.askRight i (r.value (askKey L A τ g (req i)))
  pair : ∀ i < M, ∀ j < R.N, rhs j ∈ L.right →
    offerKey L A (rhs j) = askKey L A τ g (req i) →
    AskPair P dev f w.askLeft cost.askLeft i j (l.value (known L A τ g (req i,rhs j)))

variable {w : Kernel} {cost : Charges}

omit [DecidableEq U] [DecidableEq α] [DecidableEq K] [DecidableEq F]
    [DecidableEq D] [DecidableEq Y] in
theorem Prepared.begin_run (h : Prepared L A τ g r l R T M req rhs left P dev f w cost)
    {run : Code} {c : ℕ} {Q : Store → Prop}
    (pre : Loaded P R T m) (fit : Fits dev.limit m) (h20 : m 20 = M)
    (call : ∀ x, Warm P dev R T x → Fits dev.limit x → x 18 = (M:ℤ) → x 19 = m 19 →
      (∀ j ≥ f, j < R.s ∨ T.stop ≤ j → x j=m j) →
      Achieves dev run x c Q) :
    Achieves dev (launch w.makeRight w.makeLeft run) m
      (launchTime R T cost.makeRight cost.makeLeft c) Q := by
  exact launch_run h.setup h.context (fun i hi => by rw [h.tab.keys i hi];exact h.right i hi)
    (fun i hi => by rw [h.ts.keys i hi];exact h.ticketsKey i hi) pre fit h20 call

omit [DecidableEq U] in
theorem trial_run (h : Prepared L A τ g r l R T M req rhs left P dev f w cost)
    (pre : Loaded P R T m) (fit : Fits dev.limit m)
    (h20 : m 20 = M) (h19 : m 19 = z)
    (budget : z + (returns L A τ g).card ≤ dev.limit) :
    Achieves dev w.trial m (cost.trial R T (requests L g).card (hits L A τ g).card)
      fun n => n 19 = ((z+(returns L A τ g).card:ℕ):ℤ) ∧ n 18=0 ∧ P n ∧
        Fits dev.limit n ∧ ∀ j ≥ f, j < R.s ∨ T.stop ≤ j → n j=m j := by
  apply Prepared.begin_run L A τ g r l h pre fit h20
  intro x warm fx h18 h19' keep
  have hs : Stays f EmptyCells P := fun m n hp e =>
    h.context _ _ hp (fun j hj _ => e _ hj (fun _ h => False.elim h))
  have init : Warm (Guard P f R T EmptyCells m) dev R T x :=
    ⟨⟨warm.context,fun _ hj ht _ => keep _ hj ht⟩,warm.outer,warm.inner⟩
  have a := read_counts L A τ g r l h.setup.dummy (Guard.stays hs) h.tab h.ts h.order
    w.askRight w.askLeft cost.askRight cost.askLeft
    (fun i hi m hm => h.ask i hi m hm.1)
    (fun i hi j hj hr he m hm => h.pair i hi j hj hr he m hm.1)
    fx init h18 (h19'.trans h19) budget
  exact a.imp fun _ q => ⟨q.2.2.1,q.2.1,q.1.context.1,q.2.2.2,
    fun _ hj ht => q.1.context.2 _ hj ht (fun _ h => False.elim h)⟩

end Word3.Probe.Link
