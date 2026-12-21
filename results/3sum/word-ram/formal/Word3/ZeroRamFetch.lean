import Word3.Machine

/-!
A contiguous packet starts beyond the low register window. Each row begins
with its length, followed by pairs of signed readouts and target coefficients.
The RAM consumes both members, multiplies them, and accumulates in dest.
-/

namespace Word3.Zero.Low.Packet

open Word3.Ram

/-- Registers p through p+4 hold the pointer, one, remaining count, and two data words. -/
def fetch (p dst : Nat) : Code :=
  .seq (.atom (.load dst p)) (.atom (.bin p .add p (p+1)))

def setup (p dest : Nat) : Code :=
  .seq (.atom (.const (p+1) 1)) (.seq (fetch p (p+2)) (.atom (.const dest 0)))

def multiply (p dest : Nat) : Code :=
  .seq (fetch p (p+3)) (.seq (fetch p (p+4))
    (.seq (.atom (.bin (p+3) .mul (p+3) (p+4)))
      (.seq (.atom (.bin dest .add dest (p+3))) (.atom (.bin (p+2) .sub (p+2) (p+1))))))

def row (p dest : Nat) : Code :=
  .seq (setup p dest) (.loop (p+2) (multiply p dest))

def Frame (p dest : Nat) (m n : Store) : Prop :=
  ∀ i, i ≠ dest → (i < p ∨ p+5 ≤ i) → n i = m i

structure Cursor (p a k : Nat) (m : Store) : Prop where
  ptr : m p = (a : Int)
  one : m (p+1) = 1
  rem : m (p+2) = (k : Int)

variable {I m n z : Store} {r s L p dest dst a k : Nat}

theorem Frame.trans (h₁ : Frame p dest m n) (h₂ : Frame p dest n z) : Frame p dest m z :=
  fun i h hi => (h₂ i h hi).trans (h₁ i h hi)

theorem fetch_run (hd : p+2 ≤ dst) (hs : dst < s) (ha : a < s) (hl : a+1 ≤ L)
    (hm : m p = (a : Int)) (hone : m (p+1) = 1) (hw : (m a).natAbs ≤ L) :
    ∃ n, Run I r s L (fetch p dst) m n 33 ∧ n p = ((a+1 : Nat) : Int) ∧ n dst = m a ∧
      ∀ i, i ≠ p → i ≠ dst → n i = m i := by
  let u := Instr.load dst p
  let x := u.step I m
  have he : Instr.value I m u = m a := by simp [u, Instr.value, hm]
  have h₁ : Run I r s L (.atom u) m x 16 := by
    apply Run.atom
    · change dst < s ∧ p < s ∧ 0 ≤ m p ∧ (m p).toNat < s
      rw [hm, Int.toNat_natCast]
      exact ⟨hs, by omega, by omega, ha⟩
    · rwa [he]
  have hx : x = set m dst (m a) := by rw [show x = u.step I m from rfl, Instr.step, he]; rfl
  let v := Instr.bin p .add p (p+1)
  have hv : Instr.value I x v = ((a+1 : Nat) : Int) := by
    change x p + x (p+1) = _
    rw [hx, set_ne _ _ (by omega : p ≠ dst), set_ne _ _ (by omega : p+1 ≠ dst), hm, hone]
    omega
  have h₂ : Run I r s L (.atom v) x (v.step I x) 16 := by
    apply Run.atom
    · exact ⟨by omega, by omega, by omega⟩
    · rwa [hv, Int.natAbs_natCast]
  refine ⟨_, .seq h₁ h₂, (set_same _ _ _).trans hv, ?_, ?_⟩
  · exact (set_ne _ _ (by omega : dst ≠ p)).trans (by rw [hx, set_same])
  · intro i hi hj
    exact (set_ne _ _ hi).trans (by rw [hx, set_ne _ _ hj])

theorem setup_run (hd : dest < p) (h₀ : p+5 ≤ a) (hs : a < s) (hl : a+1 ≤ L)
    (hk : k ≤ L) (hm : m p = (a : Int)) (hv : m a = (k : Int)) :
    ∃ n, Run I r s L (setup p dest) m n 67 ∧ Cursor p (a+1) k n ∧
      n dest = 0 ∧ Frame p dest m n := by
  let x := set m (p+1) 1
  have h₁ : Run I r s L (.atom (.const (p+1) 1)) m x 16 :=
    .atom (by change p+1 < s; omega) (by change 1 ≤ L; omega)
  have hc : x a = (k : Int) := (set_ne _ _ (by omega : a ≠ p+1)).trans hv
  obtain ⟨y, h₂, hy, hyk, hfy⟩ := fetch_run (I := I) (r := r) (m := x)
    (dst := p+2) (Nat.le_refl _) (by omega) hs hl
    ((set_ne _ _ (by omega : p ≠ p+1)).trans hm) (set_same _ _ _)
    (by rwa [hc, Int.natAbs_natCast])
  let z := set y dest 0
  have h₃ : Run I r s L (.atom (.const dest 0)) y z 16 :=
    .atom (by change dest < s; omega) (Nat.zero_le _)
  refine ⟨z, .seq h₁ (.seq h₂ h₃), ⟨?_, ?_, ?_⟩, set_same _ _ _, ?_⟩
  · exact (set_ne _ _ (by omega : p ≠ dest)).trans hy
  · exact (set_ne _ _ (by omega : p+1 ≠ dest)).trans
      ((hfy _ (by omega) (by omega)).trans (set_same _ _ _))
  · exact (set_ne _ _ (by omega : p+2 ≠ dest)).trans (hyk.trans hc)
  · intro i hi hj
    exact (set_ne _ _ hi).trans ((hfy _ (by omega) (by omega)).trans
      (set_ne _ _ (by omega : i ≠ p+1)))

theorem multiply_run {x y : Int}
    (hd : dest < p) (h₀ : p+5 ≤ a) (hs : a+2 ≤ s) (hl : a+2 ≤ L)
    (hk : k ≤ L) (hc : Cursor p a (k+1) m)
    (hx : m a = x) (hy : m (a+1) = y)
    (hwx : x.natAbs ≤ L) (hwy : y.natAbs ≤ L)
    (hwxy : (x*y).natAbs ≤ L) (hw' : (m dest + x*y).natAbs ≤ L) :
    ∃ n, Run I r s L (multiply p dest) m n 118 ∧ Cursor p (a+2) k n ∧
      n dest = m dest + x*y ∧ Frame p dest m n := by
  obtain ⟨m₁, h₁, hptr₁, hv₁, hf₁⟩ := fetch_run (I := I) (r := r) (m := m)
    (dst := p+3) (s := s) (a := a) (L := L) (by omega) (by omega) (by omega)
    (by omega) hc.ptr hc.one (by rwa [hx])
  have hone₁ : m₁ (p+1) = 1 := (hf₁ _ (by omega) (by omega)).trans hc.one
  have hnext : m₁ (a+1) = y := (hf₁ _ (by omega) (by omega)).trans hy
  obtain ⟨m₂, h₂, hptr₂, hv₂, hf₂⟩ := fetch_run (I := I) (r := r) (m := m₁)
    (dst := p+4) (s := s) (a := a+1) (L := L) (by omega) (by omega) hs hl
    hptr₁ hone₁ (by rwa [hnext])
  have hvx : m₂ (p+3) = x := (hf₂ _ (by omega) (by omega)).trans (hv₁.trans hx)
  have hvy := hv₂.trans hnext
  let m₃ := set m₂ (p+3) (x*y)
  let prod := Instr.bin (p+3) .mul (p+3) (p+4)
  have hp : Instr.value I m₂ prod = x*y := by change m₂ (p+3) * m₂ (p+4) = _; rw [hvx, hvy]
  have h₃ : Run I r s L (.atom prod) m₂ m₃ 16 := by
    have h : prod.step I m₂ = m₃ := by rw [Instr.step, hp]; rfl
    rw [← h]
    exact .atom ⟨by omega, by omega, by omega⟩ (by rwa [hp])
  have hd₃ : m₃ dest = m dest := (set_ne _ _ (by omega : dest ≠ p+3)).trans
    ((hf₂ _ (by omega) (by omega)).trans (hf₁ _ (by omega) (by omega)))
  let m₄ := set m₃ dest (m dest + x*y)
  let add := Instr.bin dest .add dest (p+3)
  have hadd : Instr.value I m₃ add = m dest + x*y := by
    change m₃ dest + m₃ (p+3) = _
    rw [hd₃, show m₃ (p+3) = x*y from set_same _ _ _]
  have h₄ : Run I r s L (.atom add) m₃ m₄ 16 := by
    have h : add.step I m₃ = m₄ := by rw [Instr.step, hadd]; rfl
    rw [← h]
    exact .atom ⟨by omega, by omega, by omega⟩ (by rwa [hadd])
  have hkeep : ∀ i, i ≠ dest → i ≠ p+3 → m₄ i = m₂ i :=
    fun _ h₁ h₂ => (set_ne _ _ h₁).trans (set_ne _ _ h₂)
  have hone : m₄ (p+1) = 1 := (hkeep _ (by omega) (by omega)).trans
    ((hf₂ _ (by omega) (by omega)).trans hone₁)
  have hrem : m₄ (p+2) = ((k+1 : Nat) : Int) := (hkeep _ (by omega) (by omega)).trans
    ((hf₂ _ (by omega) (by omega)).trans ((hf₁ _ (by omega) (by omega)).trans hc.rem))
  let m₅ := set m₄ (p+2) (k : Int)
  let dec := Instr.bin (p+2) .sub (p+2) (p+1)
  have hdec : Instr.value I m₄ dec = (k : Int) := by
    change m₄ (p+2) - m₄ (p+1) = _
    rw [hrem, hone]
    omega
  have h₅ : Run I r s L (.atom dec) m₄ m₅ 16 := by
    have h : dec.step I m₄ = m₅ := by rw [Instr.step, hdec]; rfl
    rw [← h]
    exact .atom ⟨by omega, by omega, by omega⟩ (by rwa [hdec, Int.natAbs_natCast])
  refine ⟨m₅, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ h₅))),
    ⟨?_, ?_, set_same _ _ _⟩, ?_, ?_⟩
  · exact (set_ne _ _ (by omega : p ≠ p+2)).trans
      ((hkeep _ (by omega) (by omega)).trans hptr₂)
  · exact (set_ne _ _ (by omega : p+1 ≠ p+2)).trans hone
  · exact (set_ne _ _ (by omega : dest ≠ p+2)).trans (set_same _ _ _)
  · intro i hi hj
    exact (set_ne _ _ (by omega : i ≠ p+2)).trans ((hkeep _ hi (by omega)).trans
      ((hf₂ _ (by omega) (by omega)).trans (hf₁ _ (by omega) (by omega))))

end Word3.Zero.Low.Packet
