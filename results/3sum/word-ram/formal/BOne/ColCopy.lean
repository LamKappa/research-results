import BOne.ColCell

/- Adapted from Word3/ColumnCopy.lean, W1. B1 parameter and address specialization. -/

/-!
Optional transfer from a reusable result buffer. The transfer reads
only first representatives and leaves all uninitialized rows alone.
It charges one indexed copy per original target and high label.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace BOne.Bins.Batch
open Word3
open Word3.Columns hiding pick fast_left fast_right capacity columnFor retainedCells required_columnFor high size columns live live_valid Decoded decoded_of_output Large dim z digit_small p_high high_small size_power size_charge clocks areas minWord words register readProgram cost Loaded read_run need tariff
open Word3.Ram

variable {X : Type} {C : Context X} {κ p m a g : ℕ} [Fact p.Prime] {kit : BOne.Setup.Rig κ p m a}
    (A : Batch C kit g) (src : X → ℕ)

def length (j : Ord C κ p) := A.width j.1.1

def row (j : Ord C κ p) (i : Fin (A.length j)) :=
  rowOf p (high p m a (C.n j.1.1)) (A.inst j.1.1).c i

def label (j : Ord C κ p) (i : Fin (A.length j)) :=
  highOf p (high p m a (C.n j.1.1)) (A.inst j.1.1).c i

def expected (j : Ord C κ p) (i : Fin (A.length j)) :=
  A.value j.1.1 (job j) ((A.inst j.1.1).C (A.row j i)) (A.label j i)

def lookup (j : Ord C κ p) (i : Fin (A.length j)) :=
  cellID (A.rep j.1.1 (A.row j i)) (A.label j i)

theorem bound (j : Ord C κ p) (i : Fin (A.length j)) :
    (A.expected j i).natAbs ≤ (C.n j.1.1+2)^readDegree (BOne.Dims.base κ) g (capacity p) :=
  corrected_bound kit (A.raw.valid j.1.1) (A.q j.1.1)
    (List.get_mem _ j.1.2) (A.row j i) (A.label j i)

def current (j : Ord C κ p) (pos : ℕ) (y : Store) :=
  Corrected (A.inst j.1.1) (A.rep j.1.1) (A.value j.1.1) (job j) pos y

theorem current_read {j : Ord C κ p} {pos : ℕ} {y : Store}
    (h : A.current j pos y) (i : Fin (A.length j)) :
    y (pos + A.lookup j i) = A.expected j i := by
  have he := h _ ((A.repOk _).idem (A.row j i)) (A.label j i)
  rw [(A.repOk _).same] at he
  exact he

theorem current_of_installed {j : Ord C κ p} {pos : ℕ} {y : Store}
    (h : Fill.Installed y pos (A.expected j)) : A.current j pos y := by
  intro i _ E
  obtain ⟨h₁,h₂⟩ := splitCell i E
  have hv := h ⟨cellID i E,cellID_lt i E⟩
  unfold expected row label at hv
  erw [h₁,h₂] at hv
  exact hv

structure HasSource (j : Ord C κ p) (D : Device) (r : Store) : Prop where
  data : C.ready j.1.1 D r
  room : C.first+2 ≤ C.fence j.1.1
  counter : r C.first = (j.1.2.val:ℤ)
  lo : C.fence j.1.1 ≤ src j.1.1
  hi : src j.1.1 + A.length j ≤ D.words
  value : A.current j (src j.1.1) r

def buffered : Context (Ord C κ p) where
  n j := C.n j.1.1
  first := C.first+2
  fence j := C.fence j.1.1
  ready := A.HasSource src
  stable := by
    intro j D r y h k
    refine ⟨C.stable h.data (k.expand (by omega) le_rfl),h.room,(k _ (.inl (by omega))).trans h.counter,
      h.lo,h.hi,?_⟩
    intro i hi E
    exact (k _ (.inr (h.lo.trans (Nat.le_add_right ..)))).trans (h.value i hi E)

theorem parent : Embeds (A.buffered src) C (fun j => j.1.1) :=
  ⟨fun _ => rfl,by simp [buffered],fun _ => rfl,fun h => h.data⟩

theorem bufIndex : NatFast (A.buffered src) (fun j => j.1.2.val) :=
  NatFast.reg _ C.first (show C.first < C.first+2 by omega) (fun h => h.counter)
    ((A.parent src).bound A.numFast.word |>.of_le (fun j => j.1.2.isLt.le))

theorem bufSite : NatFast (A.buffered src) A.site :=
  ((A.parent src).nat A.colFast).add ((A.bufIndex src).mul ((A.parent src).nat A.widthFast))

theorem bufWidth : NatFast (A.buffered src) A.length := (A.parent src).nat A.widthFast

theorem bufValues (hs : NatFast C src) : Fill.Local (A.buffered src) A.length A.expected := by
  intro Y E π e i hi
  have eg := (A.parent src).chain e
  have hh := eg.nat ((high_width kit.cfg A.raw).capacity p)
  have hlookup : NatFast E (fun y => A.lookup (π y) (i y)) := by
    apply cell_fast (u:=i) (p:=p)
      (H:=fun y => high p m a (C.n (π y).1.1))
      (v:=fun y => A.rep (π y).1.1)
      (eg.nat A.ptrFast) (eg.bound A.raw.target.word) hh hi
    intro y D m hr
    have hv := A.ready (eg.ready hr)
    exact ⟨hv.2.1.ptr_bound,hv.2.2⟩
  apply Fast.load ((eg.nat hs).add hlookup)
  · intro y D r hr
    have hu : A.HasSource src (π y) D r := e.ready hr
    have hlt : A.lookup (π y) (i y) < A.length (π y) := cellID_lt _ _
    exact ⟨(Nat.add_lt_add_left hlt _).trans_le hu.hi,A.current_read hu.value _⟩
  exact ⟨readDegree (BOne.Dims.base κ) g (capacity p),fun y => by rw [eg.n];exact A.bound _ _⟩

end BOne.Bins.Batch
