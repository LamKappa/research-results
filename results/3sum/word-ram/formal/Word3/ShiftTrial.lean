import Word3.ShiftAccess
import Word3.LinearChoice

/-! One replacement is tested without copying the matrix. A settled
test reads all bits of the direct name and the row-major threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Schedule
open Ram Orbit Orbit.Shifts
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {k : ℕ}
    {M N baseAt : X → ℕ} {R : (x : X) → Rows (Fin (M x)) (N x) k}

variable {i : (x : X) → Fin (M x)} {j : (x : X) → Fin (N x)}
    {s : X → ℕ} {g : (x : X) → Binary (N x)}

theorem Access.update (h : Access C R) (hi : NatFast C (fun x => (i x).val))
    (hj : NatFast C (fun x => (j x).val)) (v : Shift k) :
    Access C (M:=M) (N:=N) (fun x => write (R x) (i x) (j x) v) := by
  constructor
  intro Y E π e a ha b hb
  have hp : Tests E (fun y => a y=i (π y)) :=
    Tests.change (P:=fun y => (a y).val=(i (π y)).val) (ha.eq (e.nat hi))
      fun _ => Fin.ext_iff.symm
  have hq : Tests E (fun y => b y=j (π y)) :=
    Tests.change (P:=fun y => (b y).val=(j (π y)).val) (hb.eq (e.nat hj))
      fun _ => Fin.ext_iff.symm
  apply (Ram.Static.ite (hp.and hq) (Ram.Static.const E v) (h.get e a ha b hb)).change
  intro y
  by_cases p : a y=i (π y)
  · by_cases q : b y=j (π y) <;> simp [write,p,q]
  · simp [write,p]

open scoped Classical

theorem eachBit {P : (x : X) → Fin (N x) → Prop} [∀ x i, Decidable (P x i)] (hn : Width C N)
    (h : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
      ∀ a : (y : Y) → Fin (N (π y)), NatFast E (fun y => (a y).val) →
        Tests E (fun y => P (π y) (a y))) :
    Tests C (fun x => ∀ a, P x a) := by
  have enough : ReadEach C N (fun x a => boolNat (¬P x a)) :=
    fun e a ha => (h e a ha).not
  have z := NatFast.sum (f:=fun x a => boolNat (¬P x a)) hn.read hn.short.tiny enough
  apply Tests.change (P:=fun x => (∑ a, boolNat (¬P x a))=0) (z.eq (NatFast.const C 0))
  intro x
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [boolNat]

theorem settled_fast (hn : Width C N) (hs : NatFast C s)
    (hi : NatFast C fun x => (i x).val) (hg : Series C g) :
    Tests C (fun x => settled (cells (M x) (N x) (s x)) (i x) (g x)) := by
  let p := fun x j => g x j ≠ 0 → (i x,j) ∈ cells (M x) (N x) (s x)
  refine Tests.change (P:=fun x => ∀a, p x a) (eachBit (P:=p) hn ?_) (fun _ => Iff.rfl)
  intro Y E π emb a ha
  have t₁ := (hg.get emb a ha).test (fun y => y ≠ 0)
  have coord := ha.add ((emb.nat hn.read).mul (emb.nat hi))
  have t₂ : Tests E (fun y => (finProdFinEquiv (i (π y),a y)).val < s (π y)) :=
    coord.lt (emb.nat hs)
  apply Tests.change (t₁.and t₂).not
  intro y
  unfold p
  rw [cell_iff,←not_lt]
  tauto

end Word3.Schedule
