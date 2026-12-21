import Word3.RankScanPrice

/-!
Concrete evaluation from a supplied score table. The result is a replay
theorem, not a free table-construction rule. Only reached scores have to be
present. For a streaming implementation Evaluations in RankScanRam is the
interface to the corresponding instruction trees.
-/

namespace Word3.Rank.ScanRam
open Word3.Ram Finset
variable {M : Type} {I m : Store} {r s w : ℕ} {C : Context M}

def readColumn (q : ℕ) : Evaluation where
  code :=
    .seq (.atom (.const 1 3))
    (.seq (.atom (.bin 2 .mul 6 1))
    (.seq (.atom (.const 1 (↑(14+q) : ℤ)))
    (.seq (.atom (.bin 2 .add 1 2))
          (.atom (.load 0 2)))))
  price _ := 84

def stored : Stages := ⟨readColumn 0,readColumn 1,readColumn 2⟩

def cell (q j : ℕ) := 14 + q + j*3

def Supplies (R : Checks M) (row : ℕ → M) (N : ℕ) (m : Store) : Prop :=
  ∀ j < N,
    m (cell 0 j) = ↑(R.first.value (row j)) ∧
    (R.first.Pass (row j) → m (cell 1 j) = ↑(R.second.value (row j))) ∧
    (R.Reached (row j) → m (cell 2 j) = ↑(R.third.value (row j)))

def payload (R : Checks M) (row : ℕ → M) (N : ℕ) : Payload where
  data := Supplies R row N
  frame := by
    intro m u hm he j hj
    obtain ⟨ha,hb,hc⟩ := hm j hj
    exact ⟨(he _ (by unfold cell;omega)).trans ha,
      fun h => (he _ (by unfold cell;omega)).trans (hb h),
      fun h => (he _ (by unfold cell;omega)).trans (hc h)⟩

theorem evaluated (I : Store) (r : ℕ) (hs : 14+C.count*3 ≤ s) (hw : s ≤ w)
    {T : Test M} (ht : GoodWidth w T) {q : ℕ} (hq : q < 3) {mask : M → Prop}
    (read : ∀ j < C.count, mask (C.row j) → ∀ m, C.data m →
      m (cell q j) = ↑(T.value (C.row j))) :
    Evaluates C I r s w (readColumn q) T mask := by
  intro j hj hit m hm
  let m₁ := set m 1 3
  let m₂ := set m₁ 2 (↑(j*3) : ℤ)
  let m₃ := set m₂ 1 (↑(14+q) : ℤ)
  let m₄ := set m₃ 2 (↑(cell q j) : ℤ)
  let m₅ := set m₄ 0 (T.value (C.row j))
  have haddr : cell q j < s := by unfold cell;omega
  have r₁ : Run I r s w (.atom (.const 1 3)) m m₁ 16 :=
    DotRam.atom_value (i := .const 1 3) (z := 3) (by simp [Instr.access];omega)
      rfl (by simp;omega)
  have r₂ : Run I r s w (.atom (.bin 2 .mul 6 1)) m₁ m₂ 16 :=
    DotRam.atom_value (i := .bin 2 .mul 6 1) (z := ↑(j*3))
      (by simp [Instr.access];omega) (by simp [Instr.value,Op.eval,m₁,Ram.set,hm.curr])
      (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.const 1 (↑(14+q) : ℤ))) m₂ m₃ 16 :=
    DotRam.atom_value (i := .const 1 (↑(14+q) : ℤ)) (z := ↑(14+q))
      (by simp [Instr.access];omega) rfl (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.bin 2 .add 1 2)) m₃ m₄ 16 :=
    DotRam.atom_value (i := .bin 2 .add 1 2) (z := ↑(cell q j))
      (by simp [Instr.access];omega) (by simp [Instr.value,Op.eval,m₃,m₂,Ram.set,cell])
      (by rw [Int.natAbs_natCast];omega)
  have hold (a : ℕ) (ha : 3 ≤ a) : m₄ a = m a :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))))
  have hptr : m₄ 2 = ↑(cell q j) := set_same _ _ _
  have r₅ : Run I r s w (.atom (.load 0 2)) m₄ m₅ 16 :=
    DotRam.atom_value (i := .load 0 2) (z := ↑(T.value (C.row j)))
      (by simp [Instr.access,hptr];omega)
      (by rw [Instr.value,hptr,Int.toNat_natCast,hold _ (by unfold cell;omega)];exact read _ hj hit _ hm.data)
      (by rw [Int.natAbs_natCast];exact ht.val _)
  have stable (a) (ha : 3 ≤ a) : m₅ a = m a := (set_ne _ _ (by omega)).trans (hold _ ha)
  exact ⟨m₅,84,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ r₅))),le_rfl,set_same _ _ _,
    C.frame hm.data (fun a ha => stable _ (by omega)), fun a ha _ => stable _ (by omega)⟩

theorem stored_price (C : Context M) : whole C stored ≤ C.count*658+3 := by
  unfold whole
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _j ∈ range C.count, 658 := by
      apply sum_le_sum
      intro j _
      unfold payable
      simp only [stored,readColumn]
      split_ifs <;> omega
    _ = _ := by simp

variable {p d K : ℕ} [hp : Fact p.Prime]

def replay (p d K : ℕ) (R : Checks (Index p d K)) :=
  menuContext p d K R (payload R (FieldRam.atRow p d K) (FieldRam.height p d K))

theorem stored_run (I : Store) (r : ℕ) (R : Checks (Index p d K)) (hR : R.Sound)
    (h : Space (replay p d K R) s w) (hs : 14 + FieldRam.height p d K * 3 ≤ s)
    (hm : Header (replay p d K R) 0 m) :
    ∃ out t j, Run I r s w (scan R stored) m out t ∧ t ≤ FieldRam.height p d K * 658 + 3 ∧
      j < FieldRam.height p d K ∧ FieldRam.atRow p d K j = chooseIndex p d K R ∧
      Done (replay p d K R) j out ∧ ∀ k < j, ¬Good (replay p d K R) k := by
  have ev : Evaluations (replay p d K R) I r s w stored := by
    refine ⟨evaluated I r hs h.width h.a (by decide) ?_,evaluated I r hs h.width h.b (by decide) ?_,
      evaluated I r hs h.width h.c (by decide) ?_⟩
    · intro j hj _ m data
      exact (data j hj).1
    · intro j hj mask m data
      exact (data j hj).2.1 mask
    · intro j hj mask m data
      exact (data j hj).2.2 mask
  obtain ⟨out,t,j,run,ht,hj,he,done,early⟩ := menu_run hR ev h hm
  exact ⟨out,t,j,run,ht.trans (stored_price _),hj,he,done,early⟩

end Word3.Rank.ScanRam
