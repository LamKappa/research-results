import Word3.QuickChoice

/-! The compiled fold runs downwards. At the start of a step the
accumulator is in slot a, the current index in slot a+1. -/
set_option autoImplicit false
namespace Word3.Ram.Counter

variable {X : Type} {C : Context X} {N : X → ℕ} {V : X → ℕ → ℤ}
    {a endAt w i : ℕ} {x : X} {D : Device} {m u : Store}

abbrev Range (N : X → ℕ) := (x : X) × Fin (N x)

def env (C : Context X) (N : X → ℕ) (V : X → ℕ → ℤ) (a : ℕ) (ha : C.first ≤ a) :
    Context (Range N) where
  n y := C.n y.1
  first := a+3
  fence y := C.fence y.1
  ready y D m := C.ready y.1 D m ∧ m a = V y.1 (y.2.val+1) ∧ m (a+1) = (y.2.val:ℤ)
  stable := by
    intro y D m u h k
    exact ⟨C.stable h.1 (k.expand (by omega) le_rfl),
      (k _ (.inl (by omega))).trans h.2.1,(k _ (.inl (by omega))).trans h.2.2⟩

theorem down (C : Context X) (N : X → ℕ) (V : X → ℕ → ℤ) (a : ℕ) (ha : C.first ≤ a) :
    Embeds (env C N V a ha) C Sigma.fst :=
  ⟨fun _ => rfl,by simp [env];omega,fun _ => rfl,fun h => h.1⟩

theorem index (hN : Bound C.n N) (V : X → ℕ → ℤ) (a : ℕ) (ha : C.first ≤ a) :
    NatFast (env C N V a ha) (fun y => y.2.val) :=
  NatFast.reg _ (a+1) (by simp [env]) (fun h => h.2.2)
    (((down C N V a ha).bound hN).of_le (fun y => y.2.isLt.le))

def Held (s N : X → ℕ) (V : X → ℕ → ℤ) :=
  ∃ w, ∀ x i, i ≤ N x → (V x i).natAbs ≤ (s x+2)^w

theorem acc (h : Held C.n N V) (a : ℕ) (ha : C.first ≤ a) :
    Fast (env C N V a ha) (fun y => V y.1 (y.2.val+1)) := by
  obtain ⟨w,hw⟩ := h
  exact Fast.reg _ a (by simp [env]) (fun k => k.2.1) ⟨w,fun y => hw _ _ y.2.isLt⟩

def body (a : ℕ) (code : Code) :=
  Code.seq (.atom (.bin (a+1) .sub (a+1) (a+2))) (.seq code (.atom (.copy a (a+3))))

def program (a : ℕ) (start size code : Code) :=
  Code.seq start (.seq size (.seq (.atom (.const (a+2) 1)) (.loop (a+1) (body a code))))

structure Inv (C : Context X) (x : X) (D : Device) (a endAt w : ℕ)
    (N : X → ℕ) (V : X → ℕ → ℤ) (start : Store) (i : ℕ) (m : Store) : Prop where
  room : Init C x D m endAt w
  index : i ≤ N x
  frame : Keep start m a endAt
  result : m a = V x i
  todo : m (a+1) = (i:ℤ)
  one : m (a+2) = 1

theorem Inv.dec (h : Inv C x D a endAt w N V u (i+1) m)
    (he : a+3 < endAt) :
    Run D.input D.length D.words D.limit (.atom (.bin (a+1) .sub (a+1) (a+2)))
      m (set m (a+1) i) 16 := by
  have t := h.room
  have addr : (Instr.bin (a+1) .sub (a+1) (a+2)).access D.words D.length m :=
    ⟨t.addr (by omega),t.addr (by omega),t.addr (by omega)⟩
  have e : (Instr.bin (a+1) .sub (a+1) (a+2)).value D.input m = i := by
    simp [Instr.value,Op.eval,h.todo,h.one]
  have hi := t.valid (a+1)
  rw [h.todo] at hi
  have hr := Run.atom addr (by rw [e];omega : ((Instr.bin (a+1) .sub (a+1) (a+2)).value
    D.input m).natAbs ≤ D.limit)
  simpa only [Instr.step,Instr.dest,e] using hr

def Next (C : Context X) (N : X → ℕ) (V : X → ℕ → ℤ) (a : ℕ) (ha : C.first ≤ a) :=
  Plan (env C N V a ha) (fun y => V y.1 y.2.val) (a+3)

end Word3.Ram.Counter
