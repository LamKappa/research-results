import Word3.Growth

/-! A local computation has a literal code tree, a static number of
scratch cells and separate exponents for its clock and its word bound.
Only a specified prefix and the live arrays past a fence may be read
as inputs. No charges or addresses are supplied to running code. -/
set_option autoImplicit false
namespace Word3.Ram

structure Context (X : Type) where
  n : X → ℕ
  first : ℕ
  fence : X → ℕ
  ready : X → Device → Store → Prop
  stable : ∀ {x D m u}, ready x D m → Keep m u first (fence x) → ready x D u

variable {X Y : Type} {C : Context X} {x : X} {D : Device}
    {a b t w u v i j : ℕ} {m n : Store} {f g : X → ℤ}

structure Init (C : Context X) (x : X) (D : Device) (m : Store) (endAt w : ℕ) : Prop where
  data : C.ready x D m
  room : endAt ≤ C.fence x
  cells : C.fence x ≤ D.words
  short : D.words ≤ D.limit
  bound : (C.n x+2)^w ≤ D.limit
  valid : Fits D.limit m

theorem Init.weaken (r : Init C x D m a w) (h : b ≤ a) (k : v ≤ w) :
    Init C x D m b v :=
  ⟨r.data,h.trans r.room,r.cells,r.short,(raised (size_two _) k).trans r.bound,r.valid⟩

theorem Init.after (r : Init C x D m a w) {c : Code}
    (run : Run D.input D.length D.words D.limit c m n t) (h : Keep m n i j)
    (hi : C.first ≤ i) (hj : j ≤ a) : Init C x D n a w :=
  ⟨C.stable r.data (h.expand hi (hj.trans r.room)),r.room,r.cells,r.short,r.bound,
    run.safe r.valid⟩

theorem Init.update (r : Init C x D m a w) (hi : C.first ≤ i) (hj : i < a)
    {z : ℤ} (hz : z.natAbs ≤ D.limit) : Init C x D (set m i z) a w := by
  refine ⟨C.stable r.data (Keep.store _ _ hi (hj.trans_le r.room)),r.room,r.cells,
    r.short,r.bound,?_⟩
  intro j
  by_cases e : j=i
  · subst j;rwa [set_same]
  · rw [set_ne _ _ e]; exact r.valid j

theorem Init.addr (r : Init C x D m a w) (hi : i < a) : i < D.words :=
  hi.trans_le (r.room.trans r.cells)

theorem Init.width (r : Init C x D m a w) (h : i ≤ w) : (C.n x+2)^i ≤ D.limit :=
  (raised (size_two _) h).trans r.bound

structure Plan (C : Context X) (f : X → ℤ) (a : ℕ) where
  code : Code
  finish : ℕ
  large : a < finish
  clock : ℕ
  word : ℕ
  run : ∀ {x D m}, Init C x D m finish word →
    ∃ y t, Run D.input D.length D.words D.limit code m y t ∧
      t ≤ bits (C.n x)^clock ∧ Keep m y a finish ∧ y a = f x

structure Fast (C : Context X) (f : X → ℤ) : Prop where
  word : Bound C.n (fun x => (f x).natAbs)
  program : ∀ a, C.first ≤ a → Nonempty (Plan C f a)

def NatFast (C : Context X) (f : X → ℕ) := Fast C (fun x => (f x:ℤ))

theorem Fast.change (h : Fast C f) (he : ∀ x, f x = g x) : Fast C g :=
  (funext he : f=g) ▸ h

theorem NatFast.change {f g : X → ℕ} (h : NatFast C f) (he : ∀ x, f x = g x) :
    NatFast C g := (funext he : f=g) ▸ h

theorem NatFast.word {f : X → ℕ} (h : NatFast C f) : Bound C.n f := by
  simpa using Fast.word h

theorem Fast.pull (h : Fast C f) {E : Context Y} (π : Y → X)
    (sn : ∀ y, E.n y = C.n (π y)) (sl : C.first ≤ E.first)
    (sf : ∀ y, E.fence y ≤ C.fence (π y))
    (ok : ∀ {y D m}, E.ready y D m → C.ready (π y) D m)
    (enough : ∀ {y D m}, E.ready y D m → E.fence y ≤ D.words → C.fence (π y) ≤ D.words) :
    Fast E (fun y => f (π y)) := by
  obtain ⟨w,hw⟩ := h.word
  refine ⟨⟨w,fun y => by rw [sn];exact hw _⟩,fun a ha => ?_⟩
  obtain ⟨p⟩ := h.program a (sl.trans ha)
  refine ⟨p.code,p.finish,p.large,p.clock,p.word,?_⟩
  intro y D m r
  have u := r.bound
  rw [sn] at u ⊢
  exact p.run ⟨ok r.data,r.room.trans (sf y),enough r.data r.cells,r.short,u,r.valid⟩

theorem Fast.const (C : Context X) (z : ℤ) : Fast C (fun _ => z) := by
  refine ⟨Bound.const _ _,fun a _ => ⟨.atom (.const a z),a+1,Nat.lt_succ_self _,
    16,z.natAbs,?_⟩⟩
  intro x D m r
  have h := (fixed (size_two (C.n x)) z.natAbs).trans r.bound
  exact ⟨set m a z,16,.atom (r.addr (by omega)) h, fixed (bits_two _) _,
    Keep.store m z le_rfl (by omega),set_same ..⟩

theorem NatFast.const (C : Context X) (k : ℕ) : NatFast C (fun _ => k) :=
  Fast.const C k

theorem Fast.reg (C : Context X) (i : ℕ)
    (hi : i < C.first) (hg : ∀ {x D m}, C.ready x D m → m i = f x)
    (hw : Bound C.n fun x => (f x).natAbs) : Fast C f := by
  refine ⟨hw,fun a ha => ⟨.atom (.copy a i),a+1,Nat.lt_succ_self _,16,0,?_⟩⟩
  intro x D m r
  exact ⟨set m a (m i),16,.atom ⟨r.addr (by omega),r.addr (by omega)⟩
    (r.valid i),fixed (bits_two _) _,Keep.store _ _ le_rfl (by omega),
    (set_same ..).trans (hg r.data)⟩

theorem NatFast.reg {f : X → ℕ} (C : Context X) (i : ℕ) (hi : i < C.first)
    (hg : ∀ {x D m}, C.ready x D m → m i = (f x:ℤ)) (hw : Bound C.n f) :
    NatFast C f :=
  Fast.reg C i hi hg (by simpa)

end Word3.Ram
