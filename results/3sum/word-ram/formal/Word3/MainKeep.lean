import Word3.MainArena

/-! The three mutable caller fields are deliberately excluded. Nothing
in the selected projection, the representative tables or the shift
matrix depends on these temporary controls. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}

def spareSlot (i : ℕ) := i = header rankOrder+12 ∨ i = header rankOrder+33 ∨
  i = header rankOrder+34

def needed (J : Job p rankOrder) (i : ℕ) := J.static i ∧ ¬spareSlot i

variable {J : Job p rankOrder} {b W : ℕ} {P : J.Final}

theorem state_move (h : J.State J.l J.t P s) (v : J.Valid) (r : J.Regions b W)
    (eq : ∀ i, needed J i → y i = s i) : J.State J.l J.t P y := by
  have order := r.order
  have e₀ : J.preserve s y := by
    intro i hi
    unfold Job.retainedSlot Job.inputSlot at hi
    apply eq
    unfold needed Job.static spareSlot
    omega
  refine ⟨h.fixed.move v r e₀,Job.offsets_move r v h.offsets ?_,
    h.ids.move v r ?_,h.labels.move ?_,?_⟩
  · exact fun i _ _ => eq _ (by unfold needed Job.static spareSlot;omega)
  · exact fun i _ _ => eq _ (by unfold needed Job.static spareSlot;omega)
  · exact fun i _ _ => eq _ (by unfold needed Job.static spareSlot;omega)
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.counts
    constructor <;> apply Eq.trans (eq _ (by unfold needed Job.static spareSlot;omega)) <;> assumption

theorem flags_move (h : J.Marked P s) (r : J.Regions b W)
    (eq : ∀ i, needed J i → y i = s i) : J.Marked P y := by
  have ord := r.order
  have endOf := r.full
  have ht : J.total = J.x.a + J.x.b + J.x.c := rfl
  constructor
  · intro i; apply Eq.trans _ (h.left i)
    exact eq _ (by unfold needed Job.static spareSlot;omega)
  · intro i; apply Eq.trans _ (h.right i)
    exact eq _ (by unfold needed Job.static spareSlot;omega)
  · intro i; apply Eq.trans _ (h.target i)
    exact eq _ (by unfold needed Job.static spareSlot;omega)

theorem input_slot (r : J.Regions b W) {i : ℕ} (h : J.inputSlot i) : needed J i := by
  have ord := r.order
  unfold Job.inputSlot at h
  unfold needed Job.static spareSlot
  omega

theorem in_range (r : J.Regions b W) {i : ℕ} (h : needed J i) : i < J.tmp := by
  have ord := r.order
  unfold needed Job.static at h
  omega

omit [Fact p.Prime] in
theorem shifted {m a : ℕ} {R : Orbit.Shifts.Rows (Fin a) (bitsPer p m a) (25*m)}
    (size : J.size = a * bitsPer p m a) (h : Schedule.Stored s J.M R)
    (eq : J.unchanged s y) : Schedule.Stored y J.M R := by
  intro i j
  have b := Nat.mul_le_mul_right (bitsPer p m a) i.isLt
  rw [Nat.succ_mul] at b
  have hh : J.B = J.M+J.size := rfl
  exact (eq _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))))).trans (h i j)

end Word3.Main
