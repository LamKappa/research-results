import Word3.RankPartitionLoop

namespace Word3.Rank.Partition
open Word3.Ram DotRam
variable {s w b z n p i j acc : ℕ} {m : Store}

def clearOne : Code :=
  Raw.next (.store 17 19) <|
  Raw.next (.bin 17 .add 17 21) <|
  .atom (.bin 18 .sub 18 16)

def start (p : ℕ) : Code :=
  Raw.next (.const 15 p) <|
  Raw.next (.const 16 1) <|
  Raw.next (.copy 17 14) <|
  Raw.next (.bin 18 .mul 4 15) <|
  Raw.next (.const 19 0) <|
  Raw.next (.const 21 2) <|
  .seq (.loop 18 clearOne) (.atom (.copy 20 17))

def program (p : ℕ) := Code.seq (start p) (.loop 4 item)
def price (p n : ℕ) := 54*(n*p)+329*n+126

structure Clear (m : Store) (b z : ℕ) : Prop where
  ptr : m 17 = b
  count : m 18 = z
  zero : m 19 = 0
  one : m 16 = 1
  two : m 21 = 2

def ClearFrame (m u : Store) (b z : ℕ) := ∀ t, (t<17 ∨ 19≤t) →
  (t<b ∨ b+2*z ≤ t) → u t = m t

theorem clear_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (hb : 22 ≤ b) (hz : b+2*z ≤ s) (h : Clear m b z) :
    ∃ out, Run I r s w (.loop 18 clearOne) m out (z*54+3) ∧
      out 17 = ↑(b+2*z) ∧ (∀ j < z, out (slot b j) = 0) ∧ ClearFrame m out b z := by
  induction z generalizing m b with
  | zero =>
    exact ⟨m,.stop (by omega) (by simpa using h.count),by simpa using h.ptr,
      fun _ h => by omega,fun _ _ _ => rfl⟩
  | succ z ih =>
    let u := set m b 0
    let v := set u 17 (↑(b+2) : ℤ)
    let y := set v 18 z
    have r₁ : Run I r s w (.atom (.store 17 19)) m u 16 := by
      have rr := atom_value (m := m) (I := I) (r := r) (s := s) (w := w)
        (i := .store 17 19) (z := 0) (by simp [Instr.access,h.ptr];omega)
        h.zero (by simp)
      simpa only [Instr.dest,h.ptr,Int.toNat_natCast] using rr
    have same (t) (ht : t ≤ 21) : u t = m t := set_ne _ _ (by omega)
    have r₂ : Run I r s w (.atom (.bin 17 .add 17 21)) u v 16 :=
      atom_value (i := .bin 17 .add 17 21) (z := ↑(b+2))
        (by simp [Instr.access];omega) (by
          rw [Instr.value,same 17 (by decide),same 21 (by decide),h.ptr,h.two,Op.eval];omega)
        (by rw [Int.natAbs_natCast];omega)
    have r₃ : Run I r s w (.atom (.bin 18 .sub 18 16)) v y 16 :=
      atom_value (i := .bin 18 .sub 18 16) (z := ↑z) (by simp [Instr.access];omega)
        (by simp [Instr.value,Op.eval,v,Ram.set,same 18 (by decide),same 16 (by decide),h.one,h.count])
        (by rw [Int.natAbs_natCast];omega)
    have low (t) (ht : t<17 ∨ 19≤t) : y t = u t :=
      (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
    have fixed (t) (ht : t<17 ∨ 19≤t) (ht' : t≤21) := (low t ht).trans (same t ht')
    have hnew : Clear y (b+2) z :=
      ⟨(set_ne _ _ (by decide)).trans (set_same _ _ _),set_same _ _ _,
        (fixed _ (by decide) (by decide)).trans h.zero,(fixed _ (by decide) (by decide)).trans h.one,
        (fixed _ (by decide) (by decide)).trans h.two⟩
    obtain ⟨out,run,hptr,hvals,hf⟩ := ih (by omega) (by omega) hnew
    have rr : Run I r s w clearOne m y 50 := .seq r₁ (.seq r₂ r₃)
    rw [show z.succ*54+3 = 50+(z*54+3)+4 by omega]
    refine ⟨_,.next (by omega) (by rw [h.count];omega) rr run,?_,?_,?_⟩
    · rw [show b+2*z.succ=b+2+2*z by omega]
      exact hptr
    · intro j hj
      cases j with
      | zero =>
        rw [slot,Nat.mul_zero,Nat.add_zero]
        exact (hf _ (by omega) (Or.inl (by omega))).trans
          ((low _ (by omega)).trans (set_same _ _ _))
      | succ j =>
        rw [show slot b j.succ = slot (b+2) j by unfold slot;omega]
        exact hvals _ (by omega)
    intro t ht hout
    exact (hf _ ht (by omega)).trans ((low _ ht).trans (set_ne _ _ (by omega)))

structure Input (m : Store) (b i j n acc : ℕ) : Prop where
  score : m 0 = acc
  tag : m 2 = i
  row : m 3 = j
  count : m 4 = n
  base : m 14 = b

theorem start_run (I : Store) (r : ℕ) (hs : s ≤ w) (hb : 22 ≤ b) (hp : p ≤ w)
    (hsize : b+2*(n*p) ≤ s) (h : Input m b i j n acc) :
    ∃ out, Run I r s w (start p) m out (n*p*54+122) ∧
      Reg out p b i j n (b+2*(n*p)) acc ∧ (∀ t < n*p, out (slot b t) = 0) ∧
      preserve m out ∧ ∀ t, 22 ≤ t → (t<b ∨ b+2*(n*p) ≤ t) → out t = m t := by
  let u₁ := set m 15 p
  let u₂ := set u₁ 16 1
  let u₃ := set u₂ 17 b
  let u₄ := set u₃ 18 (↑(n*p) : ℤ)
  let u₅ := set u₄ 19 0
  let u₆ := set u₅ 21 2
  have r₁ : Run I r s w (.atom (.const 15 p)) m u₁ 16 :=
    atom_value (i := .const 15 p) (z := ↑p) (by simp [Instr.access];omega) rfl
      (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.const 16 1)) u₁ u₂ 16 :=
    atom_value (i := .const 16 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  have r₃ : Run I r s w (.atom (.copy 17 14)) u₂ u₃ 16 :=
    atom_value (i := .copy 17 14) (z := ↑b) (by simp [Instr.access];omega)
      (by simp [Instr.value,u₂,u₁,Ram.set,h.base]) (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.bin 18 .mul 4 15)) u₃ u₄ 16 :=
    atom_value (i := .bin 18 .mul 4 15) (z := ↑(n*p)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₃,u₂,u₁,Ram.set,h.count]) (by rw [Int.natAbs_natCast];omega)
  have r₅ : Run I r s w (.atom (.const 19 0)) u₄ u₅ 16 :=
    atom_value (i := .const 19 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have r₆ : Run I r s w (.atom (.const 21 2)) u₅ u₆ 16 :=
    atom_value (i := .const 21 2) (z := 2) (by simp [Instr.access];omega) rfl (by simp;omega)
  have hc : Clear u₆ b (n*p) := by constructor <;> simp [u₆,u₅,u₄,u₃,u₂,Ram.set]
  obtain ⟨u,rr,hptr,hvals,frame⟩ := clear_run I r hs hb hsize hc
  let out := set u 20 (↑(b+2*(n*p)) : ℤ)
  have r₇ : Run I r s w (.atom (.copy 20 17)) u out 16 :=
    atom_value (i := .copy 20 17) (z := ↑(b+2*(n*p))) (by simp [Instr.access];omega)
      hptr (by rw [Int.natAbs_natCast];omega)
  have run := Run.seq r₁ <| Run.seq r₂ <| Run.seq r₃ <| Run.seq r₄ <| Run.seq r₅ <|
    Run.seq r₆ (Run.seq rr r₇)
  have steady (t) (ht : t<15 ∨ 22≤t) : u₆ t = m t :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))))))
  have low (t) (ht : t<17) : out t = u₆ t :=
    (set_ne _ _ (by omega)).trans (frame _ (by omega) (by omega))
  have first (t) (ht : t<15) : out t = m t := (low _ (by omega)).trans (steady _ (by omega))
  refine ⟨out,?_,?_,?_,fun i _ hi => first i (by omega),?_⟩
  · rw [show n*p*54+122 =
        16+(16+(16+(16+(16+(16+(n*p*54+3+16+1)+1)+1)+1)+1)+1)+1 by omega]
    exact run
  · exact ⟨(first _ (by decide)).trans h.score,(first _ (by decide)).trans h.tag,
      (first _ (by decide)).trans h.row,(first _ (by decide)).trans h.count,
      (first _ (by decide)).trans h.base,(low _ (by decide)).trans
        (by simp [u₆,u₅,u₄,u₃,u₂,u₁,Ram.set]),(low _ (by decide)).trans
        (by simp [u₆,u₅,u₄,u₃,u₂,Ram.set]),set_same _ _ _⟩
  · intro t ht
    exact (set_ne _ _ (by unfold slot;omega)).trans (hvals t ht)
  intro t ht hout
  exact (set_ne _ _ (by omega)).trans ((frame t (by omega) hout).trans (steady _ (by omega)))

end Word3.Rank.Partition
