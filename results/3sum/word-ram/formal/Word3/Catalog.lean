import Word3.BankRun
import Mathlib.Tactic.FinCases

/-! Applications of the actual bank builder to the seven required
fields. The count and signed-weight inputs are distinct. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Setup
open Ram Source Trie Trie.Model Probe.Axes Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

abbrev A (x : Prepare.Data T w) := x.inst.A
abbrev B (x : Prepare.Data T w) := x.inst.B
abbrev C (x : Prepare.Data T w) := x.inst.C
abbrev fa (x : Prepare.Data T w) := x.inst.f
abbrev gb (x : Prepare.Data T w) := x.inst.g
abbrev onesA (x : Prepare.Data T w) (_ : Fin x.inst.a) := (1:ℤ)
abbrev onesB (x : Prepare.Data T w) (_ : Fin x.inst.b) := (1:ℤ)

variable (T : Routes.Kit κ p m k) (w : ℕ)
theorem colA : Column (source T w) κ (N:=fun x => x.inst.a) A :=
  ⟨(raw T w).size,(raw T w).left,fun x => x.ok.lengthA,(raw T w).colA,
    fun x => x.ok.valuesA⟩
theorem colB : Column (source T w) κ (N:=fun x => x.inst.b) B :=
  ⟨(raw T w).size,(raw T w).right,fun x => x.ok.lengthB,(raw T w).colB,
    fun x => x.ok.valuesB⟩
theorem colC : Column (source T w) κ (N:=fun x => x.inst.c) C :=
  ⟨(raw T w).size,(raw T w).target,fun x => x.ok.lengthC,(raw T w).colC,
    fun x => x.ok.valuesC⟩

structure Slot (T : Routes.Kit κ p m k) (w : ℕ) where
  size : Prepare.Data T w → ℕ
  short : ∀ x, size x ≤ x.n
  fields : Prepare.Data T w → ℕ → ℤ

def indexSlot {N : Prepare.Data T w → ℕ} (v : (x : Prepare.Data T w) → Fin (N x) → ℤ)
    (short : ∀ x, N x ≤ x.n) : Slot T w :=
  ⟨N,short,indexValue (source T w) κ v⟩

def sumsSlot {N : Prepare.Data T w → ℕ} (v f : (x : Prepare.Data T w) → Fin (N x) → ℤ)
    (short : ∀ x, N x ≤ x.n) : Slot T w :=
  ⟨N,short,sumValue (source T w) κ v f⟩

def catalog : Fin 7 → Slot T w :=
  ![indexSlot T w A (fun x => x.ok.lengthA),
    indexSlot T w B (fun x => x.ok.lengthB),
    indexSlot T w C (fun x => x.ok.lengthC),
    sumsSlot T w A onesA (fun x => x.ok.lengthA),
    sumsSlot T w B onesB (fun x => x.ok.lengthB),
    sumsSlot T w A fa (fun x => x.ok.lengthA),
    sumsSlot T w B gb (fun x => x.ok.lengthB)]

theorem build_slot (i : Fin 7) :
    Built i.val (catalog T w i).size (catalog T w i).fields := by
  fin_cases i
  · exact index (by decide : 0 < 7) (colA T w)
  · exact index (by decide : 1 < 7) (colB T w)
  · exact index (by decide : 2 < 7) (colC T w)
  · exact sums (i:=3) (f:=onesA) (by decide) (colA T w)
      (fun _ _ _ => Fast.const _ 1) 0 (fun _ _ => by simp)
  · exact sums (i:=4) (f:=onesB) (by decide) (colB T w)
      (fun _ _ _ => Fast.const _ 1) 0 (fun _ _ => by simp)
  · exact sums (i:=5) (f:=fa) (by decide) (colA T w)
      (raw T w).colf w (fun x => x.ok.weightsA)
  · exact sums (i:=6) (f:=gb) (by decide) (colB T w)
      (raw T w).colg w (fun x => x.ok.weightsB)

end Word3.Setup
