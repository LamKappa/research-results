import Word3.SeriesSum
import Word3.ShiftOrder
import Word3.OrbitBatch

/-! Fixed alphabet coefficients at physical row-major addresses. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Schedule
open Ram Orbit Orbit.Shifts
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {k : ℕ}
    {M N baseAt : X → ℕ} {R : (x : X) → Rows (Fin (M x)) (N x) k}

def Stored {m n : ℕ} (t : Store) (p : ℕ) (R : Rows (Fin m) n k) : Prop :=
  ∀ i j, t (p+i.val*n+j.val) = (encode (R i j):ℤ)

structure Access (C : Context X) {M N : X → ℕ}
    (R : (x : X) → Rows (Fin (M x)) (N x) k) : Prop where
  get : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ i : (y : Y) → Fin (M (π y)), NatFast E (fun y => (i y).val) →
    ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
      Static E (fun y => R (π y) (i y) (j y))

theorem access (hn : NatFast C N) (hb : NatFast C baseAt)
    (h : ∀ {x D t}, C.ready x D t → baseAt x+M x*N x ≤ D.words ∧ Stored t (baseAt x) (R x)) :
    Access C R := by
  constructor
  intro Y E π emb i hi j hj
  apply Static.decode _ (code_inj _)
  apply NatFast.load (((emb.nat hb).add (hi.mul (emb.nat hn))).add hj)
  · intro y D t hr
    obtain ⟨hs,hv⟩ := h (emb.ready hr)
    have a := Nat.mul_le_mul_right (N (π y)) (i y).isLt
    rw [Nat.succ_mul] at a
    exact ⟨by omega,hv _ _⟩
  · exact (Bound.const E.n (Fintype.card (Shift k))).of_le fun _ => code_le _

theorem Access.pull (h : Access C R) (emb : Embeds E C π) :
    Access E (M:=M ∘ π) (N:=N ∘ π) (fun y => R (π y)) :=
  ⟨fun f => h.get (emb.chain f)⟩

theorem Access.row (h : Access C R) (i : (x : X) → Fin (M x))
    (hi : NatFast C (fun x => (i x).val)) :
    Series C (N:=N) (fun x => R x (i x)) :=
  ⟨fun {_ _ π} emb => h.get emb (fun y => i (π y)) (emb.nat hi)⟩

theorem Access.action (h : Access C R) (hn : Width C N)
    {g : (x : X) → Binary (N x)} (hg : Series C g) :
    Series C (N:=M) (fun x => Orbit.Shifts.action (R x) (g x)) := by
  constructor
  intro Y E π emb i hi
  have f := (h.pull emb).row i hi
  have z := (hg.pull emb).zip f (fun a y => a • y)
  exact z.sum (hn.pull emb)

end Word3.Schedule
