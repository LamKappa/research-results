import Word3.ZeroRamFactor

/-!
A concrete coefficient call gathers digits from a high memory block. The caller
supplies indices and six-way tags in low registers, not evaluated coefficients.
The digit block and all unrelated memory outside the call window are preserved.
-/

namespace Word3.Zero.Low.Factor

open Word3.Ram

variable {I m : Store} {A L d j R s base data W K N h : ℕ}

theorem expand_address {s' : ℕ} {i : Instr} (ha : i.access s R m) (hs : s ≤ s') :
    i.access s' R m := by
  cases i <;> simp only [Instr.access] at * <;> omega

theorem expand_space {s' : ℕ} {code : Code} {n : Store} {t : ℕ}
    (hr : Run I R s L code m n t) (hs : s ≤ s') : Run I R s' L code m n t := by
  induction hr with
  | skip => exact .skip
  | atom ha hw => exact .atom (expand_address ha hs) hw
  | seq _ _ ih jh => exact .seq ih jh
  | test hi _ ih => exact .test (by omega) ih
  | stop hi hz => exact .stop (by omega) hz
  | next hi hn _ _ ih jh => exact .next (by omega) hn ih jh

structure Descriptor (base data : ℕ) (m : Store) (x : Digits d) (t : Term d j) : Prop where
  ptr : m (base+1) = (data : ℤ)
  digits : ∀ i, m (data+i.val) = x i
  index : ∀ k, m (digitReg base k.val) = ((t k).1.val : ℤ)
  kind : ∀ k, m (tagReg base k.val) = ((t k).2.val : ℤ)

def pickup (base k : ℕ) : Code :=
  let dst := digitReg base k
  .seq (.atom (.bin dst .add (base+1) dst)) (.atom (.load dst dst))

def gather (base : ℕ) : ℕ → Code
  | 0 => .skip
  | k+1 => .seq (gather base k) (pickup base k)

theorem pickup_run {k a : ℕ} (hslot : digitReg base k < data)
    (hsa : data+a < s) (hsL : s ≤ L) (hp : m (base+1) = (data : ℤ))
    (hi : m (digitReg base k) = (a : ℤ)) (hw : (m (data+a)).natAbs ≤ L) :
    ∃ n, Run I R s L (pickup base k) m n 33 ∧
      n (digitReg base k) = m (data+a) ∧ ∀ i, i ≠ digitReg base k → n i = m i := by
  let j := digitReg base k
  have hj : j < data := hslot
  have hlow : base+1 < j := by unfold j digitReg; omega
  let x := set m j (↑(data+a : ℕ))
  let calcAddr := Instr.bin j .add (base+1) j
  have hva : Instr.value I m calcAddr = (↑(data+a : ℕ)) := by
    change m (base+1) + m (digitReg base k) = _
    rw [hp, hi, Int.natCast_add]
  have h₁ : Run I R s L (.atom calcAddr) m x 16 := by
    have hx : calcAddr.step I m = x := by rw [Instr.step, hva]; rfl
    rw [← hx]
    exact .atom ⟨by omega, by omega, by omega⟩ (by rw [hva, Int.natAbs_natCast]; omega)
  have hx : x j = (↑(data+a : ℕ)) := set_same _ _ _
  let load := Instr.load j j
  have hvl : Instr.value I x load = m (data+a) := by
    change x (x j).toNat = _
    rw [hx, Int.toNat_natCast]
    exact set_ne _ _ (by omega)
  have h₂ : Run I R s L (.atom load) x (load.step I x) 16 := by
    apply Run.atom
    · change j < s ∧ j < s ∧ 0 ≤ x j ∧ (x j).toNat < s
      rw [hx, Int.toNat_natCast]
      omega
    · rwa [hvl]
  exact ⟨_, .seq h₁ h₂, (set_same _ _ _).trans hvl,
    fun i hi' => (set_ne _ _ hi').trans (set_ne _ _ hi')⟩

theorem gather_run {x : Digits d} {t : Term d j} {k : ℕ} (hk : k ≤ j)
    (hd : Descriptor base data m x t) (hslot : digitReg base j ≤ data)
    (hs : data+d ≤ s) (hsL : s ≤ L) (hx : ∀ i, (x i).natAbs ≤ L) :
    ∃ n, Run I R s L (gather base k) m n (34*k+1) ∧
      (∀ u : Fin j, u.val < k → n (digitReg base u.val) = x (t u).1) ∧
      (∀ i, (∀ l < k, i ≠ digitReg base l) → n i = m i) := by
  induction k with
  | zero => exact ⟨m, .skip, by intro u hu; omega, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨n, hr, hv, hf⟩ := ih (by omega)
    let u : Fin j := ⟨k, hk⟩
    have hval : u.val = k := rfl
    have hslot' : digitReg base k < data := by unfold digitReg at *; omega
    have hptr := (hf (base+1) (by intro i hi; unfold digitReg; omega)).trans hd.ptr
    have hi : n (digitReg base k) = ((t u).1.val : ℤ) :=
      (hf _ (by intro i hi; unfold digitReg; omega)).trans (hd.index u)
    have ha : n (data+(t u).1.val) = x (t u).1 :=
      (hf _ (by intro i hi; unfold digitReg at *; omega)).trans (hd.digits _)
    obtain ⟨z, hr', hz, hf'⟩ := pickup_run (I := I) (R := R) (s := s)
      (a := (t u).1.val) hslot' (by omega) hsL hptr hi (by rw [ha]; exact hx _)
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [gather, show 34*(k+1)+1 = (34*k+1)+33+1 by omega]
      have hg := Run.seq hr hr'
      exact hg
    · intro i hi'
      by_cases heq : i = u
      · subst i; exact hz.trans ha
      · have hneq : i.val ≠ k := fun h => heq (Fin.ext h)
        exact (hf' _ (by unfold digitReg; omega)).trans (hv _ (by omega))
    · intro i h
      exact (hf' i (h _ (by omega))).trans (hf i (fun l hl => h l (by omega)))

def slots (side : Side) (base j : ℕ) := digitReg base j + (tree side base j).height
def cost (side : Side) (base j : ℕ) := 34*j+1 + (tree side base j).work + 1

def runFactor (side : Side) (base j : ℕ) : Code :=
  .seq (gather base j) ((tree side base j).code (digitReg base j))

theorem factor_run (side : Side) {x : Digits d} {t : Term d j}
    (hd : Descriptor base data m x t) (hx : ∀ k, (x k).natAbs ≤ A)
    (hslot : slots side base j ≤ data) (hs : data+d ≤ s) (hsL : s ≤ L)
    (hL : atomBound A ≤ L) (hc : 6 ≤ L) (hp : atomBound A ^ j ≤ L)
    (hw : (m base).natAbs ≤ W) (hwL : W ≤ L) (hm : W * atomBound A^j ≤ L) :
    ∃ n t', Run I R s L (runFactor side base j) m n t' ∧ t' ≤ cost side base j ∧
      n (digitReg base j) = assign (component side) x (m base) t ∧
      ∀ i, i < base+2 ∨ slots side base j ≤ i → n i = m i := by
  have hlow : digitReg base j ≤ slots side base j := Nat.le_add_right _ _
  have hbound : A ≤ L := by unfold atomBound at hL; omega
  obtain ⟨x₀, hstart, hv, hf⟩ := gather_run (I := I) (R := R) (le_refl j) hd
    (hlow.trans hslot) hs hsL (fun i => (hx i).trans hbound)
  have hfixed : x₀ base = m base := hf _ (by intro; intros; unfold digitReg; omega)
  have hseen : Gathered base x₀ x t := by
    refine ⟨fun k => hv k k.isLt, ?_⟩
    intro k
    exact (hf _ (by intro i hi; unfold tagReg digitReg; omega)).trans (hd.kind k)
  obtain ⟨hcheck, hresult⟩ := tree_spec side hseen hx hL hc hp
    (by rwa [hfixed] : (x₀ base).natAbs ≤ W) hwL hm
  obtain ⟨n, l, hrun, hl, hout, hframe⟩ := Expr.execute (I := I) (r := R)
    (s := slots side base j) hcheck le_rfl
  rw [hfixed] at hresult
  refine ⟨n, _, .seq hstart (expand_space hrun (by omega)), by unfold cost; omega,
    hout.trans hresult, ?_⟩
  intro i hi
  have hf' : x₀ i = m i := hf i (by intro l hl; unfold digitReg at *; omega)
  rcases hi with hi | hi
  · exact (hframe _ (by unfold digitReg; omega)).trans hf'
  · exact (hrun.outside hi).trans hf'

theorem factor_short (side : Side) {x : Digits d} {t : Term d j}
    (hd : Descriptor base data m x t) (hx : ∀ k, (x k).natAbs ≤ A)
    (hslot : slots side base j ≤ data) (hs : data+d ≤ s) (hsL : s ≤ L)
    (hN : 2 ≤ N) (hj : j ≤ 2*K) (hw : (m base).natAbs ≤ N^h)
    (hL : 2^magnitudeBits N 0 A 0 h K ≤ L+1) :
    ∃ n t', Run I R s L (runFactor side base j) m n t' ∧ t' ≤ cost side base j ∧
      n (digitReg base j) = assign (component side) x (m base) t ∧
      ∀ i, i < base+2 ∨ slots side base j ≤ i → n i = m i := by
  have hsc := make_scale (A := A) (D := 0) (h := h) (c := 0) (d := 0) (R := 0)
    hN (by simp) (Nat.zero_le _) le_rfl le_rfl
  have hq : 6 ≤ N ^ scaleExp 0 A 0 h :=
    (fixed_le_pow hN _).trans (Nat.pow_le_pow_right (by omega) (by unfold scaleExp; omega))
  have bound : ∀ m ≤ N ^ scaleExp 0 A 0 h, m ≤ L := by
    intro m hm
    have ht : m < 2^magnitudeBits N 0 A 0 h K :=
      bits_of_scale (e := 1) hN (by omega) (by simpa using hm)
    omega
  have hp := bits_of_scale hN (show j ≤ 4+8*K by omega) (Nat.pow_le_pow_left hsc.atom j)
  have hm := bits_of_scale hN (show 1+j ≤ 4+8*K by omega) (hsc.source j).1
  exact factor_run side hd hx hslot hs hsL (bound _ hsc.atom) (bound _ hq) (by omega)
    hw (bound _ hsc.left) (by omega)

end Word3.Zero.Low.Factor
