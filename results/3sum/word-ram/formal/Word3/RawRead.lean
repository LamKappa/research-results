import Word3.ShiftBuild
import Word3.Tape
import Word3.RankDeploy

/-! Lengths and array entries are always read from the original input
tape. No precomputed projection or dictionary is a port. -/
set_option autoImplicit false
namespace Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {inst : X → Instance} {κ h : ℕ}

structure Raw (C : Context X) (inst : X → Instance) (κ h : ℕ) : Prop where
  valid : ∀ x, Admissible (inst x) (C.n x) κ h
  tape : ∀ {x D m}, C.ready x D m → D.input = (inst x).tape (C.n x) ∧ D.length = inputWords (C.n x)

theorem Raw.pull (r : Raw C inst κ h) (e : Embeds E C π) :
    Raw E (fun y => inst (π y)) κ h := by
  constructor
  · intro y;rw [e.n];exact r.valid _
  · intro y D m h;rw [e.n];exact r.tape (e.ready h)

theorem Raw.read (r : Raw C inst κ h) {j u : X → ℕ}
    (hj : NatFast C j) (ok : ∀ x, j x < inputWords (C.n x))
    (hv : ∀ x, (inst x).tape (C.n x) (j x) = u x)
    (hsmall : ∀ x, u x ≤ C.n x) : NatFast C u := by
  apply hj.port
  · intro x D t a
    obtain ⟨hi,he⟩ := r.tape a
    rw [hi,he]
    exact ⟨ok _,hv _⟩
  · exact ⟨1,fun x => by rw [pow_one];have := hsmall x;omega⟩

theorem Raw.size (r : Raw C inst κ h) : NatFast C C.n :=
  r.read (NatFast.const _ 0) (by intro;unfold inputWords;omega) (fun _ => rfl) (fun _ => le_rfl)

theorem Raw.left (r : Raw C inst κ h) : NatFast C (fun x => (inst x).a) :=
  r.read (NatFast.const _ 1) (by intro;unfold inputWords;omega) (fun _ => rfl)
    (fun x => (r.valid x).lengthA)

theorem Raw.right (r : Raw C inst κ h) : NatFast C (fun x => (inst x).b) :=
  r.read (NatFast.const _ 2) (by intro;unfold inputWords;omega) (fun _ => rfl)
    (fun x => (r.valid x).lengthB)

theorem Raw.target (r : Raw C inst κ h) : NatFast C (fun x => (inst x).c) :=
  r.read (NatFast.const _ 3) (by intro;unfold inputWords;omega) (fun _ => rfl)
    (fun x => (r.valid x).lengthC)

theorem Raw.all (r : Raw C inst κ h) : NatFast C (fun x => Rank.Raw.total (inst x)) :=
  (r.left.add r.right).add r.target

theorem Raw.offset (r : Raw C inst κ h) (k : ℕ) :
    NatFast C (fun x => Rank.Deploy.matrix k (C.n x) (inst x)) :=
  ((NatFast.const C (Rank.Deploy.reps k)).add ((NatFast.const C 3).mul r.size)).add
    ((NatFast.const C 4).mul r.all)

theorem Raw.fetch (r : Raw C inst κ h) {j : X → ℕ} {f : X → ℤ}
    (hj : NatFast C j) (ok : ∀ x, j x < inputWords (C.n x))
    (hv : ∀ x, (inst x).tape (C.n x) (j x) = f x)
    (hsmall : Bound C.n fun x => (f x).natAbs) : Fast C f := by
  apply Fast.port hj _ hsmall
  intro x D m a
  obtain ⟨hi,he⟩ := r.tape a
  rw [hi,he]
  exact ⟨ok _,hv _⟩

end Word3.Ram
