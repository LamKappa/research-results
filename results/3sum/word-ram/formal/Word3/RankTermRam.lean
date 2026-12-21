import Word3.RankTerms
import Word3.RankRam

/-! Fixed histogram reduction on the RAM. Register 40 is the dynamic base
address and 41 is the running sum. Registers 42–44 are private scratch.
Every indirect operand read and word bound is justified below. -/

namespace Word3.Rank.Terms
open Word3.Ram DotRam Finset
variable {Y : Type} {s w H b k c : ℕ} {m u v : Store} {count off : Y → ℕ}

def keep (a : ℕ) (m u : Store) : Prop := ∀ i, i < a ∨ 45 ≤ i → u i = m i

theorem keep.chain {a} (h : keep a m u) (h' : keep a u v) : keep a m v :=
  fun _ hi => (h' _ hi).trans (h _ hi)

theorem keep.weaken (h : keep 42 m u) : keep 41 m u :=
  fun i hi => h i (by omega)

structure Input (m : Store) (s b H : ℕ) (off count : Y → ℕ) : Prop where
  base : m 40 = b
  memory : 45 ≤ s
  bound : ∀ y, count y ≤ H
  address : ∀ y, 45 ≤ b+off y ∧ b+off y < s
  values : ∀ y, m (b+off y) = ↑(count y)

theorem Input.move (h : Input m s b H off count) (p : keep 41 m u) :
    Input u s b H off count :=
  ⟨(p _ (by decide)).trans h.base,h.memory,h.bound,h.address,
    fun y => (p _ (Or.inr (h.address y).1)).trans (h.values y)⟩

def single (o : ℕ) := Code.seq (.atom (.const 43 o))
  (.seq (.atom (.bin 43 .add 40 43))
  (.seq (.atom (.load 44 43)) (.atom (.bin 42 .mul 44 42))))

def product (off : Y → ℕ) : {k : ℕ} → (Fin k → Y) → Code
  | 0, _ => .atom (.const 42 1)
  | k+1, t => .seq (product off (Fin.tail t : Fin k → Y)) (single (off (t 0)))

def addOne := Code.atom (.bin 41 .add 41 42)
def sumCode (off : Y → ℕ) : List (Fin k → Y) → Code
  | [] => .skip
  | t::ts => .seq (product off t) (.seq addOne (sumCode off ts))

theorem single_run (I : Store) (r : ℕ) (hs : s ≤ w) (h : Input m s b H off count)
    (y : Y) (hv : H ≤ w) {x : ℕ} (hx : m 42 = x) (hw : count y*x ≤ w) :
    ∃ out, Run I r s w (single (off y)) m out 67 ∧ keep 42 m out ∧
      out 42 = ↑(count y*x) := by
  obtain ⟨ha,hb⟩ := h.address y
  let m₁ := set m 43 (off y)
  let m₂ := set m₁ 43 (↑(b+off y) : ℤ)
  let m₃ := set m₂ 44 (count y)
  let m₄ := set m₃ 42 (↑(count y*x) : ℤ)
  have r₁ : Run I r s w (.atom (.const 43 (off y))) m m₁ 16 :=
    atom_value (i := .const 43 (off y)) (z := ↑(off y))
      (by simp [Instr.access];omega) rfl (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 43 .add 40 43)) m₁ m₂ 16 :=
    atom_value (i := .bin 43 .add 40 43) (z := ↑(b+off y))
      (by simp [Instr.access];omega) (by simp [Instr.value,Op.eval,m₁,Ram.set,h.base])
      (by rw [Int.natAbs_natCast];omega)
  have ptr : m₂ 43 = ↑(b+off y) := set_same _ _ _
  have r₃ : Run I r s w (.atom (.load 44 43)) m₂ m₃ 16 :=
    atom_value (i := .load 44 43) (z := ↑(count y))
      (by simp [Instr.access,ptr];omega)
      (by rw [Instr.value,ptr,Int.toNat_natCast]
          exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (h.values y)))
      (by rw [Int.natAbs_natCast];exact (h.bound _).trans hv)
  have r₄ : Run I r s w (.atom (.bin 42 .mul 44 42)) m₃ m₄ 16 :=
    atom_value (i := .bin 42 .mul 44 42) (z := ↑(count y*x))
      (by simp [Instr.access];omega) (by simp [Instr.value,Op.eval,m₃,m₂,m₁,Ram.set,hx])
      (by rw [Int.natAbs_natCast];omega)
  exact ⟨m₄,.seq r₁ (.seq r₂ (.seq r₃ r₄)),fun i hi =>
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))),set_same _ _ _⟩

theorem product_bound (h : Input m s b H off count) (t : Fin k → Y) :
    ∏ i, count (t i) ≤ H^k :=
  (prod_le_prod fun _ _ => h.bound _).trans (by simp)

theorem product_run (I : Store) (r : ℕ) (hs : s ≤ w) (h : Input m s b H off count)
    (t : Fin k → Y) (hH : 1 ≤ H) (hv : H ≤ w) (hw : H^k ≤ w) :
    ∃ out, Run I r s w (product off t) m out (k*68+16) ∧ keep 42 m out ∧
      out 42 = ↑(∏ i, count (t i)) := by
  have hm := h.memory
  induction k with
  | zero =>
    have run : Run I r s w (.atom (.const 42 1)) m (set m 42 1) 16 :=
      atom_value (i := .const 42 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
    exact ⟨_,run,fun i hi => set_ne _ _ (by omega),by simp⟩
  | succ k ih =>
    obtain ⟨u,ru,hp,hval⟩ := ih (Fin.tail t) ((Nat.pow_le_pow_right hH (Nat.le_succ _)).trans hw)
    have hb := (product_bound h t).trans hw
    rw [Fin.prod_univ_succ] at hb
    obtain ⟨v,rv,hq,he⟩ := single_run I r hs (h.move hp.weaken) (t 0) hv hval hb
    rw [show k.succ*68+16 = k*68+16+67+1 by omega,Fin.prod_univ_succ]
    have rr := Run.seq ru rv
    exact ⟨v,rr,hp.chain hq,he⟩

theorem sum_run (I : Store) (r : ℕ) (hs : s ≤ w) (h : Input m s b H off count)
    (l : List (Fin k → Y)) (hH : 1 ≤ H) (hv : H ≤ w) (hpow : H^k ≤ w)
    (hc : m 41 = c) (hw : c+l.length*H^k ≤ w) :
    ∃ out, Run I r s w (sumCode off l) m out (l.length*(k*68+34)+1) ∧
      keep 41 m out ∧ out 41 = ↑(c+value count l) := by
  induction l generalizing m c with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact ⟨m,.skip,fun _ _ => rfl,by simp [value,hc]⟩
  | cons t l ih =>
    let term := ∏ i, count (t i)
    obtain ⟨u,ru,hp,he⟩ := product_run I r hs h t hH hv hpow
    have ht : term ≤ H^k := product_bound h t
    rw [List.length_cons,Nat.succ_mul] at hw
    have hm := h.memory
    let v := set u 41 (↑(c+term) : ℤ)
    have h41 := (hp 41 (by decide)).trans hc
    have rv : Run I r s w addOne u v 16 :=
      atom_value (i := .bin 41 .add 41 42) (z := ↑(c+term)) (by simp [Instr.access];omega)
        (by rw [Instr.value,h41,he,Op.eval,Int.natCast_add]) (by rw [Int.natAbs_natCast];omega)
    have side : keep 41 m v := hp.weaken.chain (fun i hi => set_ne _ _ (by omega))
    obtain ⟨z,rz,hq,hz⟩ := ih (h.move side) (c := c+term) (set_same _ _ _) (by omega)
    rw [List.length_cons,Nat.succ_mul,show l.length*(k*68+34)+(k*68+34)+1 =
      (k*68+16)+(16+(l.length*(k*68+34)+1)+1)+1 by omega]
    have run := Run.seq ru (Run.seq rv rz)
    exact ⟨_,run,side.chain hq,by simpa [value,term,Nat.add_assoc] using hz⟩

end Word3.Rank.Terms
