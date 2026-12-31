import BOne.ColArea

/- Adapted from Word3/ColumnMounted.lean, W1. B1 parameter and address specialization. -/

/-!
Invoke terminal readback with fully charged scalar compiler scratch.
All outer counters, previously archived columns, and all unrelated high
memory survive. The two outputs are contiguous in original row order.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace BOne.Bins
open Word3
open Word3.Columns hiding pick fast_left fast_right capacity columnFor retainedCells required_columnFor high size columns live live_valid Decoded decoded_of_output Large dim z digit_small p_high high_small size_power size_charge clocks areas minWord words register readProgram cost Loaded read_run need tariff
open Word3.Ram

variable {X : Type} {C : Context X} {I : X → Instance} {B ptr col out : X → ℕ}
    {κ p m a g : ℕ} [Fact p.Prime] {kit : BOne.Setup.Rig κ p m a}
    {q : (x : X) → Carry.Pattern (BOne.Dims.internal κ (C.n x))}
    {rep : (x : X) → Fin (I x).c → Fin (I x).c}

def mounted (C : Context X) (B : X → ℕ) (F : X → Fin 6 → ℤ)
    (hb : ∀ {x D m}, C.ready x D m → C.fence x ≤ B x) : Context X where
  n := C.n
  first := C.first
  fence := C.fence
  ready x D m := C.ready x D m ∧ Fill.Installed m (B x+9) (F x)
  stable := by
    intro x D m u h k
    have hspace := hb h.1
    exact ⟨C.stable h.1 k,fun i => (k _ (.inr (by omega))).trans (h.2 i)⟩

def After (kit : BOne.Setup.Rig κ p m a) (x : Instance) (n : ℕ)
    (q : Carry.Pattern (BOne.Dims.internal κ n)) (out : ℕ) (r y : Store) :=
  Decoded kit x n q out y ∧
  Untouched (dim κ n) (capacity p) (size x p m a n) out (size x p m a n) r y

def PlanReady (C : Context X) (kit : BOne.Setup.Rig κ p m a) (I : X → Instance)
    (q : (x : X) → Carry.Pattern (BOne.Dims.internal κ (C.n x)))
    (rep : (x : X) → Fin (I x).c → Fin (I x).c) (B ptr col out : X → ℕ) :=
  ∀ {x D m}, C.ready x D m → C.fence x ≤ B x ∧
    Supplied kit (I x) (C.n x) (q x) (rep x) D.words (B x) (ptr x) (col x) (out x) m

theorem read_mounted (hr : Raw C I κ g) (hl : ∀ x, BOne.Dims.cutoff κ p m a ≤ C.n x)
    (he : ∀ x, Reps (I x) (rep x)) (hb : NatFast C B)
    (h : PlanReady C kit I q rep B ptr col out)
    (hh : ∀ {x D r}, C.ready x D r →
      Fill.Installed r (B x+9)
        (fields κ p m a (C.n x) (B x) (ptr x) (col x) (out x) (carryWord (q x)))) :
    Does C (fun x => size (I x) p m a (C.n x))
      (Returned C B (fun x => After kit (I x) (C.n x) (q x) (out x - B x))) := by
  obtain ⟨clock,hclock⟩ := clocks kit.cfg (capacity p)
  obtain ⟨width,hwidth⟩ := words kit.cfg g (capacity p)
  apply invoke (clock:=clock) (width:=width) (body:=readProgram κ p) hb
  · intro x D r hs
    have harea := (h hs).2.place.low
    exact ⟨(h hs).1,by omega⟩
  intro x D r hs hw hshort hfit
  obtain ⟨hi,hlen⟩ := hr.tape hs
  have hsup := (h hs).2
  have hlo := hsup.localLoaded (hh hs)
  obtain ⟨room,reps⟩ := hsup.place.localRoom hshort
  have hv : Fits D.limit (Relocate.view (B x) r) := fun _ => hfit _
  obtain ⟨y,t,run,ht,_,decoded,frame⟩ :=
    read_run (hl x) (hr.valid x) (he x) hv room reps ((hwidth _ (hl x)).trans hw) hlo
  rw [hi,hlen]
  exact ⟨y,t,run,ht.trans (hclock _ (hl x) _),decoded,frame⟩

def Preserves (C : Context X) (B out : X → ℕ) (x : X) (d K U : ℕ) (r y : Store) :=
  ∀ i, i < C.first ∨ C.fence x ≤ i → i < B x ∨ B x+endAt d K ≤ i →
    i < out x ∨ out x+2*U ≤ i → y i = r i

theorem After.frame {u r y : Store} {x : X} {U : ℕ}
    (hsize : U = size (I x) p m a (C.n x)) (hbase : B x ≤ out x)
    (after : After kit (I x) (C.n x) (q x) (out x - B x)
      (Relocate.view (B x) u) (Relocate.view (B x) y))
    (low : ∀ i < B x, i < C.first ∨ C.fence x ≤ i → y i = u i)
    (before : Fill.Frame C (fun x => B x+9) (fun _ => 6) x r u) :
    Preserves C B out x (dim κ (C.n x)) (capacity p) U r y := by
  subst U
  intro i hi hj hk
  have bound := base_lt (dim κ (C.n x)) (capacity p)
  unfold base at bound
  apply Eq.trans _ (before i hi (by dsimp;omega))
  rcases hj with hlo|hhi
  · exact low i hlo hi
  have hf := after.2 (i-B x) (by omega)
    (by unfold Kron.Outside;omega) (by unfold Kron.Outside;omega)
  simpa only [Relocate.view,Nat.add_sub_cancel' (show B x ≤ i by omega)] using hf

end BOne.Bins
