import Word3.ShiftScore

/-! The candidate alphabet is fixed. All comparisons, including ties,
are made on the scaled integer scores. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Schedule
open Ram Orbit Orbit.Shifts
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {k : ℕ}
    {M N baseAt : X → ℕ} {R : (x : X) → Rows (Fin (M x)) (N x) k}

theorem least_read {A : Type} {F : X → A → ℕ} {L : X → ℕ} (pack : A → ℕ)
    (q : ∀ z, NatLinear C L (fun x => F x z)) (z : A) (us : List A) :
    NatLinear C L (fun x => pack (least (F x) z us)) := by
  induction us generalizing z with
  | nil => exact (NatFast.const C (pack z)).linear L
  | cons w us ih =>
    have h := NatLinear.ite (P:=fun x => F x w < F x z) ((q w).lt (q z)) (ih w) (ih z)
    apply h.change
    intro x
    rw [least]
    split <;> rfl

variable {i : (x : X) → Fin (M x*N x)} {G : Type} [Fintype G] (D : Design G k)

theorem current_cells {a n : ℕ} (i : Fin (a*n)) :
    insert (finProdFinEquiv.symm i) (cells a n (i.val+1)) = cells a n i.val := by
  unfold Shifts.cells
  rw [order_step i,List.toFinset_cons]

def pick {a n : ℕ} (i : Fin (a*n)) (R : Rows (Fin a) n k) :=
  let j := finProdFinEquiv.symm i
  least (trial D (cells a n (i.val+1)) R j.1 j.2) 0 (alphabet k)

theorem pick_read (hm : Width C M) (hn : Width C N) (h : Access C R)
    (hi : NatFast C (fun x => (i x).val)) :
    NatLinear C (fun x => 2^N x) (fun x => encode (pick D (i x) (R x))) := by
  let row := fun x => (finProdFinEquiv.symm (i x)).1
  let col := fun x => (finProdFinEquiv.symm (i x)).2
  have hr : NatFast C (fun x => (row x).val) := hi.div hn.read
  have hc : NatFast C (fun x => (col x).val) :=
    hi.mod hn.read (fun x => Nat.zero_lt_of_lt (col x).isLt)
  apply least_read (F:=fun x => trial D (cells (M x) (N x) ((i x).val+1)) (R x)
    (row x) (col x)) encode
  intro z
  apply (score_read D hm hn hi (h.update (i:=row) (j:=col) hr hc z)).change
  intro x
  unfold trial
  rw [← current_cells (i x)]

end Word3.Schedule
