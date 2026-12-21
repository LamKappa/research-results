import Word3.LinkDebit

/-! Calls between the key programs and the directory preserve words
18..19 and 24..39, except for an explicit destination 30 or 38. The
descriptor contents, both directories and the signed buffer persist
beyond each query. Additional low scratch is 40 up to the fence. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {A : Type} {S : Array A} {R T : Spec} {P : Store → Prop} {f : ℕ}

def room (a : ℕ) (S : Array A) (R : Spec) :=
  a ≤ R.C ∧ ∀ k, S.valid k → S.atWord k < R.C ∨ R.stop ≤ S.atWord k

structure Layout (D : Device) (f : ℕ) (R T : Spec) (S : Array A) : Prop where
  right : R.a=24
  left : T.a=32
  low : 44 ≤ f
  arr : FitsArray D S
  high : ∀ k, S.valid k → f ≤ S.atWord k
  spaceR : room f S R
  spaceT : room f S T

def Stays (f : ℕ) (S : Array A) (P : Store → Prop) :=
  ∀ m n, P m → (∀ j ≥ f, (∀ a, S.valid a → j ≠ S.atWord a) → n j=m j) → P n

structure Warm (P : Store → Prop) (D : Device) (R T : Spec) (m : Store) : Prop where
  context : P m
  outer : ∃ t, Opened R D t m
  inner : ∃ u, Opened T D u m

def Buffering (P : Store → Prop) (D : Device) (R T : Spec) (S : Array A)
    (v : State A) (m : Store) := Warm P D R T m ∧ Held S v m

def Saves (f dst : ℕ) (m n : Store) :=
  (∀ j ≥ 18, j < 40 → j ≠ dst → n j=m j) ∧ (∀ j ≥ f, n j=m j)

def Snap (f : ℕ) (S : Array A) (m n : Store) :=
  (∀ j, 24 ≤ j → j < 30 → n j=m j) ∧
  (∀ j, 32 ≤ j → j < 38 → n j=m j) ∧
  (∀ j ≥ f, (∀ a, S.valid a → j ≠ S.atWord a) → n j=m j)

theorem Layout.snap (p : Layout D f R T S) (h : Stays f S P)
    (w : Warm P D R T m) (e : Snap f S m n) : Warm P D R T n := by
  have press (q : Spec) (hs : room f S q) (j : ℕ) (hj : q.C ≤ j) (h' : j < q.stop) : n j=m j := by
    apply e.2.2 j (hs.1.trans hj)
    intro a ha
    have := hs.2 a ha
    omega
  obtain ⟨r,hr⟩ := w.outer
  obtain ⟨t,ht⟩ := w.inner
  exact ⟨h m n w.context e.2.2,
    ⟨r,hr.keep ⟨by rw [p.right];exact e.1,press _ p.spaceR⟩⟩,
    ⟨t,ht.keep ⟨by rw [p.left];exact e.2.1,press _ p.spaceT⟩⟩⟩

theorem Layout.warm (p : Layout D f R T S) (h : Stays f S P)
    (w : Warm P D R T m) (e : Saves f j m n) (dst : j=30 ∨ j=38 ∨ j=40) :
    Warm P D R T n :=
  p.snap h w ⟨fun i hi ht => e.1 i (by omega) (by omega) (by omega),
    fun i hi ht => e.1 i (by omega) (by omega) (by omega),fun i hi _ => e.2 i hi⟩

theorem Layout.held (p : Layout D f R T S) {v : State A}
    (hv : Held S v m) (e : ∀ j ≥ f, n j=m j) : Held S v n :=
  ⟨fun _ hk => (e _ (p.high _ hk)).trans (hv.val _ hk),hv.mag⟩

theorem Layout.quiet (p : Layout D f R T S) (h : Stays f S P) :
    Quiet (Warm P D R T) := by
  intro m n w e
  have := p.low
  exact p.snap h w ⟨fun i hi ht => e i (by omega) (by omega) (by omega) (by omega),
    fun i hi ht => e i (by omega) (by omega) (by omega) (by omega),
    fun i hi _ => e i (by omega) (by omega) (by omega) (by omega)⟩

theorem Layout.steady (p : Layout D f R T S) (h : Stays f S P) :
    Link.steady (Warm P D R T) := by
  intro m n w e
  have := p.low
  exact p.snap h w ⟨fun i hi _ => e i (by omega) (by omega),
    fun i hi _ => e i (by omega) (by omega),fun i hi _ => e i (by omega) (by omega)⟩

theorem Layout.live_steady (p : Layout D f R T S) (h : Stays f S P) (v : State A) :
    Link.steady (Buffering P D R T S v) := by
  intro m n w e
  have := p.low
  exact ⟨p.steady h m n w.1 e,p.held w.2 (fun i hi => e i (by omega) (by omega))⟩

theorem Layout.calm (p : Layout D f R T S) (h : Stays f S P) (a : ℕ)
    (ha : a=24 ∨ a=32) : Calm (Buffering P D R T S) a := by
  intro v m n w e
  have := p.low
  exact ⟨p.quiet h m n w.1 (fun i hi _ h1 h2 => e i hi (by omega)),
    p.held w.2 (fun i hi => e i (by omega) (by omega))⟩

end Word3.Probe.Link
