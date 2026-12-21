import Word3.LinkFill

/-! Populating the records and constructing the linked index is one
charged call. Storage before and after the designated interval is
preserved, including the other table when two calls are composed. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {A : Type} {S : Array A} {R T : Spec} {P : Store → Prop} {f : ℕ}

def boot (a : ℕ) (body : Code) := Code.seq (fill a body) (install a)
def bootTime (q : Spec) (fee : ℕ) :=
  fillTime q.N fee + installTime q.d q.N + 1

theorem Valid.bound {q : Spec} (h : Valid q D) : q.s+2*q.N ≤ q.stop := by
  obtain ⟨_,_,hr,hs,_⟩ := h.bounds
  unfold Spec.stop endAt past edge;omega

theorem Valid.bound' {q : Spec} (h : Valid q D) : q.s ≤ q.C :=
  (Nat.le_add_right _ _).trans h.region.records

variable {q : Spec} {body : Code} {fee : ℕ}

theorem boot_run (v : Valid q D) (he : q.a=24 ∨ q.a=32)
    (hf : 44 ≤ f) (lo : f ≤ q.s) (loc : Local f q.s q.stop P)
    (make : ∀ i < q.N, Produce P D f body fee i (q.code i))
    (a : Inputs q m) (fit : Fits D.limit m) (hp : P m) :
    Achieves D (boot q.a body) m (bootTime q fee) fun n =>
      (∃ t, Opened q D t n) ∧ P n ∧ Fits D.limit n ∧
      (∀ j, 19 ≤ j → j < 40 → j ≠ q.a+5 → n j=m j) ∧
      (∀ j ≥ f, j < q.s ∨ q.stop ≤ j → n j=m j) := by
  have hb := v.bound
  have hc := v.bound'
  obtain ⟨x,t₁,r₁,c₁,rows,ax,⟨lx,hx⟩,_,fx⟩ := fill_run v he hf lo loc make a fit hp
  obtain ⟨y,t₂,r₂,c₂,oy,fy,ey⟩ := install_run v ax fx rows
  have e (j : ℕ) (hj : f ≤ j) (ht : j < q.s ∨ q.stop ≤ j) :=
    (ey j (by omega) (by omega) (by omega)).trans (hx j hj (by omega))
  exact ⟨_,_,r₁.seq r₂,by unfold bootTime;omega,oy,loc _ _ hp e,fy,
    fun j hj ht he => (ey j (by omega) he (.inl (by omega))).trans (lx j hj ht),e⟩

structure Setup (D : Device) (f : ℕ) (R T : Spec) : Prop where
  low : 44 ≤ f
  right : R.a=24
  left : T.a=32
  head : f ≤ R.s
  gap : R.stop ≤ T.s
  roomR : Valid R D
  roomT : Valid T D

structure Loaded (P : Store → Prop) (R T : Spec) (m : Store) : Prop where
  data : P m
  one : Inputs R m
  two : Inputs T m

def prime (u v : Code) := Code.seq (boot 24 u) (boot 32 v)
def primeTime (R T : Spec) (a b : ℕ) := bootTime R a + bootTime T b + 1

theorem Setup.bounds (h : Setup D f R T) :
    44 ≤ f ∧ f ≤ R.s ∧ R.s ≤ R.C ∧ R.C ≤ R.stop ∧ R.stop ≤ T.s ∧
    T.s ≤ T.C ∧ T.C ≤ T.stop ∧ T.stop ≤ D.words ∧ D.words ≤ D.limit := by
  obtain ⟨_,_,_,h1,_⟩ := h.roomR.bounds
  obtain ⟨_,_,_,h2,_,hw⟩ := h.roomT.bounds
  exact ⟨h.low,h.head,h.roomR.bound',by unfold Spec.stop endAt past edge;omega,h.gap,
    h.roomT.bound',by unfold Spec.stop endAt past edge;omega,h.roomT.extra,hw⟩

theorem prime_run (h : Setup D f R T) (loc : Local f R.s T.stop P)
    {u v : Code} {a b : ℕ}
    (first : ∀ i < R.N, Produce P D f u a i (R.code i))
    (next : ∀ i < T.N, Produce P D f v b i (T.code i))
    (load : Loaded P R T m) (fit : Fits D.limit m) :
    Achieves D (prime u v) m (primeTime R T a b) fun n =>
      Warm P D R T n ∧ Fits D.limit n ∧
      (∀ j, 19 ≤ j → j < 40 → j ≠ 29 → j ≠ 37 → n j=m j) ∧
      (∀ j ≥ f, j < R.s ∨ T.stop ≤ j → n j=m j) := by
  have hb := h.bounds
  have hr := h.right
  have ht := h.left
  have lR : Local f R.s R.stop P := fun m n hm e =>
    loc _ _ hm fun j hj he => e _ hj (by omega)
  have lT : Local f T.s T.stop P := fun m n hm e =>
    loc _ _ hm fun j hj he => e _ hj (by omega)
  obtain ⟨x,t₁,r₁,c₁,⟨a',op⟩,px,fx,lx,hx⟩ :=
    boot_run h.roomR (.inl hr) h.low h.head lR first load.one fit load.data
  have init : Inputs T x :=
    ⟨(lx _ (by omega) (by omega) (by omega)).trans load.two.source,
      (lx _ (by omega) (by omega) (by omega)).trans load.two.count,
      (lx _ (by omega) (by omega) (by omega)).trans load.two.link,
      (lx _ (by omega) (by omega) (by omega)).trans load.two.root,
      (lx _ (by omega) (by omega) (by omega)).trans load.two.depth⟩
  obtain ⟨y,t₂,r₂,c₂,oy,py,fy,ly,hy⟩ :=
    boot_run h.roomT (.inr ht) h.low (by omega) lT next init fx px
  rw [hr] at r₁
  rw [ht] at r₂
  have e : Preserves R x y :=
    ⟨fun _ _ _ => ly _ (by omega) (by omega) (by omega),fun _ _ _ => hy _ (by omega) (by omega)⟩
  exact ⟨_,_,r₁.seq r₂,by unfold primeTime;omega,⟨py,⟨a',op.keep e⟩,oy⟩,fy,
    fun _ hj h' _ _ => (ly _ hj h' (by omega)).trans (lx _ hj h' (by omega)),
    fun _ hj _ => (hy _ hj (by omega)).trans (hx _ hj (by omega))⟩

end Word3.Probe.Link
