import Word3.ShiftTrial
import Word3.QuickProduct

/-! Conditional moment terms. Each factor is a fixed table value, so
multiplication across all rows stays within a short word. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Schedule
open Ram Orbit Orbit.Shifts
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {k : ℕ}
    {M N baseAt : X → ℕ} {R : (x : X) → Rows (Fin (M x)) (N x) k}
variable {s : X → ℕ} {g : (x : X) → Binary (N x)}
  {G : Type} [Fintype G] (D : Design G k)
open scoped Classical

theorem weight_fast (hn : Width C N) (hg : Series C g) :
    NatFast C (fun x => Shifts.weight (g x)) := by
  unfold Shifts.weight
  apply NatFast.sum hn.read hn.short.tiny
  intro Y E π h j hj
  exact (hg.get h j hj) (fun u => if u = 0 then 0 else 1)

def ceiling (b : Bool) := 1+prior D b+ ∑ a, resolved D b a

theorem bounded (b : Bool) {n a : ℕ} (S : Chosen (Fin a) n) (R : Rows (Fin a) n k)
    (g : Binary n) (i : Fin a) :
    termNat D b S R g i ≤ ceiling D b := by
  unfold termNat ceiling
  split
  · exact (Finset.single_le_sum (f:=resolved D b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)).trans (Nat.le_add_left ..)
  · omega

theorem scored (b : Bool) (hm : Width C M) (hn : Width C N)
    (hs : NatFast C s) (h : Access C R) (hg : Series C g) :
    NatFast C (fun x => ∏ i, termNat D b (cells (M x) (N x) (s x)) (R x) (g x) i) := by
  have hact := h.action hn hg
  refine NatFast.product hm (D:=ceiling D b) (by unfold ceiling;omega)
    (fun _ _ => bounded D b _ _ _ _) ?_
  intro Y E π em i hi
  have settled' := settled_fast (i:=i) (hn.pull em) (em.nat hs) hi (hg.pull em)
  have v := hact.get em i hi (resolved D b)
  apply (NatFast.ite settled' v (NatFast.const E (prior D b))).change
  intro y
  unfold termNat
  rfl

def unitCost {n a : ℕ} (b : Bool) (s : ℕ) (R : Rows (Fin a) n k) (g : Binary n) :=
  if g=0 then 0 else Shifts.value b n (Shifts.weight g) *
      ∏ i, termNat D b (cells a n s) R g i

theorem unit_fast (b : Bool) (hm : Width C M) (hn : Width C N)
    (hs : NatFast C s) (h : Access C R) (hg : Series C g) :
    NatFast C (fun x => unitCost D b (s x) (R x) (g x)) := by
  have z : Series C (N:=N) (fun x => (0:Binary (N x))) :=
    ⟨fun _ _ _ => Ram.Static.const _ 0⟩
  have hv : NatFast C (fun x => Shifts.value b (N x) (Shifts.weight (g x))) := by
    have hw := weight_fast hn hg
    cases b
    · exact (hn.read.sub hw).fixedPower (hn.short.of_le (fun _ => Nat.sub_le ..)) 2
    · exact hw.fixedPower (hn.short.of_le (fun _ => weight_le _)) 2
  exact NatFast.ite (Series.equal hn hg z) (NatFast.const C 0)
    (hv.mul (scored D b hm hn hs h hg))

end Word3.Schedule
