import Word3.LinkStart
import Word3.LinkStream

/-! A directory pair is rebuilt in private scratch for each pass.
The 20th word gives the number of pending requests. The immutable
caller state is preserved on the same charged execution. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {A : Type} {S : Array A} {R T : Spec} {P : Store → Prop} {f : ℕ}

def launch (x y run : Code) := Code.seq (prime x y) (.seq (.atom (.copy 18 20)) run)
def launchTime (R T : Spec) (a b c : ℕ) := primeTime R T a b + 18 + c

def disjoint (f : ℕ) (R T : Spec) (S : Array A) :=
  ∀ i, S.valid i → f ≤ S.atWord i ∧ (S.atWord i < R.s ∨ T.stop ≤ S.atWord i)

def Guard (P : Store → Prop) (f : ℕ) (R T : Spec) (S : Array A) (m n : Store) :=
  P n ∧ ∀ j ≥ f, (j < R.s ∨ T.stop ≤ j) →
    (∀ i, S.valid i → j ≠ S.atWord i) → n j=m j

def EmptyCells : Array Unit := ⟨fun _ => False,fun _ => 0,fun _ _ _ _ _ => rfl⟩

theorem Guard.local (h : Local f R.s T.stop P) :
    Local f R.s T.stop (Guard P f R T S m) := by
  intro x y hx e
  exact ⟨h _ _ hx.1 e,fun _ hj hj' h => (e _ hj hj').trans (hx.2 _ hj hj' h)⟩

theorem Guard.stays (h : Stays f S P) :
    Stays f S (Guard P f R T S m) := by
  intro x y hx e
  exact ⟨h _ _ hx.1 e,fun _ hj hj' h => (e _ hj h).trans (hx.2 _ hj hj' h)⟩

theorem Setup.layout (h : Setup D f R T) (ha : FitsArray D S)
    (hg : disjoint f R T S) : Layout D f R T S := by
  have := h.bounds
  exact ⟨h.right,h.left,h.low,ha,fun i hi => (hg i hi).1,
    ⟨by omega,fun i hi => by have := hg i hi;omega⟩,
    ⟨by omega,fun i hi => by have := hg i hi;omega⟩⟩

theorem Setup.dummy (h : Setup D f R T) : Layout D f R T EmptyCells :=
  h.layout ⟨by have := h.bounds;omega,fun _ h => False.elim h⟩ (fun _ h => False.elim h)

theorem Guard.warm (h : Warm P D R T m) (hf : 44 ≤ f)
    (hr : R.a = 24) (ht : T.a = 32) (lo : f ≤ R.C) (lo' : f ≤ T.C)
    (loc : Local f R.s T.stop P) :
    Warm P D R T (Ram.set m 18 (m 20)) := by
  obtain ⟨t,ho⟩ := h.outer
  obtain ⟨u,hi⟩ := h.inner
  exact ⟨loc m _ h.context (fun _ _ _ => set_ne _ _ (by omega)),
    ⟨t,ho.keep ⟨fun _ _ _ => set_ne _ _ (by omega),fun _ _ _ => set_ne _ _ (by omega)⟩⟩,
    ⟨u,hi.keep ⟨fun _ _ _ => set_ne _ _ (by omega),fun _ _ _ => set_ne _ _ (by omega)⟩⟩⟩

theorem launch_run (h : Setup D f R T) (loc : Local f R.s T.stop P)
    {u v run : Code} {a b c M : ℕ} {Q : Store → Prop}
    (first : ∀ i < R.N, Produce P D f u a i (R.code i))
    (next : ∀ i < T.N, Produce P D f v b i (T.code i))
    (load : Loaded P R T m) (fit : Fits D.limit m)
    (count : m 20 = M)
    (work : ∀ x, Warm P D R T x → Fits D.limit x → x 18 = (M:ℤ) → x 19 = m 19 →
      (∀ j ≥ f, j < R.s ∨ T.stop ≤ j → x j=m j) →
      Achieves D run x c Q) :
    Achieves D (launch u v run) m (launchTime R T a b c) Q := by
  obtain ⟨x,t₁,r₁,c₁,hx,fx,lx,ex⟩ := prime_run h loc first next load fit
  have := h.bounds
  let y := Ram.set x 18 (x 20)
  have ry : Run D.input D.length D.words D.limit (.atom (.copy 18 20)) x y 16 :=
    .atom ⟨by omega,by omega⟩ (fx _)
  have wy : Warm P D R T y :=
    Guard.warm hx h.low h.right h.left (by omega) (by omega) loc
  have h18 : y 18 = M := (set_same ..).trans
    ((lx _ (by decide) (by decide) (by decide) (by decide)).trans count)
  have h19 : y 19 = m 19 := (set_ne _ _ (by decide : 19 ≠ 18)).trans
    (lx _ (by decide) (by decide) (by decide) (by decide))
  obtain ⟨n,t₂,r₂,c₂,q⟩ := work y wy (ry.safe fx) h18 h19
    (fun _ hj ht => (set_ne _ _ (by omega)).trans (ex _ hj ht))
  exact ⟨_,_,r₁.seq (ry.seq r₂),by unfold launchTime;omega,q⟩

end Word3.Probe.Link
