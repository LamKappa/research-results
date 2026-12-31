import BOne.ChildTape

/-! Place a complete child run in an arbitrary larger band.
Initialisation, including the padded input and all zeros, is charged. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
namespace Child
open Word3.Ram.Relocate Word3.Probe.Link
variable (A : Child κ w)
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {n B : X → ℕ} {u : X → Instance}

def loaded (n : X → ℕ) (u : X → Instance) (x : X) := A.initial (n x) (u x)
def output (n : X → ℕ) (u : X → Instance) (x : X) := A.fields (n x) (u x)
def dest (B n : X → ℕ) (x : X) := B x + gate (n x)
def length (u : X → Instance) (x : X) := 4*(u x).c
def planted (n : X → ℕ) (u : X → Instance) (x : X) (_ y : Store) :=
  Fill.Installed y (gate (n x)) (A.output n u x)

theorem Source.length (h : Source C n u) : NatFast C (Child.length u) :=
  (NatFast.const C 4).mul h.lengthC

theorem alloc (h : Source C n u) : NatFast C (A.arena ∘ n) :=
  h.gate.add (((NatFast.const C A.cost).mul ((Budget.read h.size).pow Budget.space)).change
    (g:=fun x => A.size (n x)) (fun x => (A.size_eq (n x)).symm))

theorem limits (h : Source C n u) : Bound C.n (fun x => limit (n x+2) A.d) :=
  (h.size.word.add (Bound.const _ 4)).pow A.d

theorem small (h : Source C n u) (ok : ∀ x, Admissible (u x) (n x+2) (κ+3) w) :
    Small C (N:=Child.length u) (A.output n u) := by
  obtain ⟨k,hk⟩ := A.limits h
  exact ⟨k,fun x i => (A.fits (ok x) i.val).trans (hk x)⟩

theorem place {m : Store} {r a b : ℕ} {f : Fin r → ℤ}
    (t : Fill.Installed (view a m) b f) : Fill.Installed m (a+b) f :=
  fun i => by rw [Nat.add_assoc];exact t i

theorem clock32 (n t : ℕ) : 32*t ≤ charge n t 32 := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.le_succ t) (fixed (bits_two n) 32)

theorem clock11 (n a t : ℕ) (h : a ≤ 10*t) : a+t+1 ≤ charge n t 11 := by
  apply le_trans _ (Nat.mul_le_mul_left (t+1) (fixed (bits_two n) 11))
  omega

theorem invoke (h : Source C n u) (ok : ∀ x, Admissible (u x) (n x+2) (κ+3) w)
    (hb : NatFast C B) (g : Fill.Free C B (A.arena ∘ n)) :
    Does (holding C B (A.loaded n u)) (A.time ∘ n)
      (Stays (holding C B (A.loaded n u)) B (A.arena ∘ n) (A.planted n u)) := by
  obtain ⟨r,hr⟩ := A.limits h
  refine framed_call (word:=r) (clock:=32) (c:=Host.translate A.code)
    ((forget C B _).nat hb) (fun r => g.place r.1) ?_
  intro x D m t fit short safe
  let R : Device := ⟨D.input,D.length,A.arena (n x),D.limit⟩
  have p : Fill.Installed (view (B x) m) 0 (A.initial (n x) (u x)) := by
    intro i
    rw [Nat.zero_add]
    exact t.2.2.2 i
  have q : A.arena (n x) ≤ D.limit :=
    (Nat.le_add_left ..).trans ((g.place t.1).2.trans short)
  obtain ⟨y,l,v,le,out⟩ := A.execute (D:=R) (ok x) p le_rfl q
    ((hr x).trans fit) (fun _ => safe _)
  exact ⟨y,l,v,le.trans (clock32 (C.n x) (A.time (n x))),out⟩

theorem fill (h : Source C n u) (ok : ∀ x, Admissible (u x) (n x+2) (κ+3) w)
    (hb : NatFast C B) (g : Fill.Free C B (A.arena ∘ n)) :
    Does C (A.time ∘ n) (fun x D m y => C.ready x D y ∧ Fill.Frame C B (A.arena ∘ n) x m y ∧
      Fill.Installed y (dest B n x) (A.output n u x)) := by
  have a : Fill.Local C (A.arena ∘ n) (A.loaded n u) :=
    fun e j hj => (h.pull e).blank hj
  have start := Fill.start (f:=A.loaded n u) g hb (A.alloc h) a
  refine rescale (T:=fun x => A.arena (n x)+A.time (n x)) ?_ ?_
  · refine start.seq (A.invoke h ok hb g) (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · intro x D m y _ r
      obtain ⟨j,k⟩ := g.place r.1
      exact ⟨r.1,j,k,r.2.2⟩
    · intro x D m y z a b c
      have f : Fill.Frame C B (A.arena ∘ n) x m z :=
        fun i hi l => (c.2 i hi l).trans (b.2.1 i hi l)
      exact ⟨Arrays.ready g a f,f,place c.1⟩
  · exact ⟨11,fun x => clock11 (C.n x) (A.arena (n x)) (A.time (n x)) (A.clock (n x))⟩

end Child
end BOne.Single
