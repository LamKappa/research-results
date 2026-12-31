import BOne.MainArena

/- Adapted from Word3/MainKeep.lean in W1 for the B1 integer design. -/

/-! The three mutable caller fields are deliberately excluded. Nothing
in the selected projection or the representative tables depends on these temporary controls. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}

def spareSlot (i : ℕ) := i = header BOne.Size.order+12 ∨ i = header BOne.Size.order+33 ∨
  i = header BOne.Size.order+34

def needed (J : Job p BOne.Size.order) (i : ℕ) := J.static i ∧ ¬spareSlot i

variable {J : Job p BOne.Size.order} {b W : ℕ} {P : J.Final}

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

end BOne.Main
