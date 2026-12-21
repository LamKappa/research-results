import Word3.DirectCode

namespace Word3.Direct
open Ram

variable {x : Instance} {n κ h w : ℕ} {m : Store}

structure Reads (x : Instance) (n w : ℕ) (m : Store) (a : Term) (z : ℤ) : Prop where
  ok : a.Ready (box x n w) m 12 40
  val : a.val (x.tape n) m = z

theorem Reads.small {a : Term} {z : ℤ} (r : Reads x n w m a z) : z.natAbs ≤ w := by
  rw [← r.val]
  exact r.ok.width

theorem Reads.add {a b : Term} {y z : ℤ} (r : Reads x n w m a y) (s : Reads x n w m b z)
    (h : (y+z).natAbs ≤ w) : Reads x n w m (plus a b) (y+z) := by
  have eq : (plus a b).val (x.tape n) m = y+z := by rw [plus,Term.val,r.val,s.val];rfl
  refine ⟨⟨r.ok,s.ok,?_⟩,eq⟩
  change ((plus a b).val (x.tape n) m).natAbs ≤ w
  rwa [eq]

theorem Reads.scale {a b : Term} {y z : ℤ} (r : Reads x n w m a y) (s : Reads x n w m b z)
    (h : (y*z).natAbs ≤ w) : Reads x n w m (times a b) (y*z) := by
  have eq : (times a b).val (x.tape n) m = y*z := by rw [times,Term.val,r.val,s.val];rfl
  refine ⟨⟨r.ok,s.ok,?_⟩,eq⟩
  change ((times a b).val (x.tape n) m).natAbs ≤ w
  rwa [eq]

theorem Reads.literal {v : ℕ} (hv : v ≤ w) : Reads x n w m (imm v) v :=
  ⟨show (v:ℤ).natAbs ≤ w by simpa using hv,rfl⟩

theorem Reads.reg {i : ℕ} {z : ℤ} (hi : i < 12) (hm : m i = z)
    (h : z.natAbs ≤ w) : Reads x n w m (.reg i) z := by
  subst z
  exact ⟨⟨by simp [box,device,directWords]; omega, .inl hi,h⟩,rfl⟩

theorem Reads.head {i v : ℕ} (hi : i < 4) (hw : directWords n ≤ w)
    (hv : v ≤ n) (hc : x.tape n i = v) : Reads x n w m (header i) v := by
  have p : i < inputWords n := by unfold inputWords; omega
  unfold directWords at hw
  constructor
  · rw [header,Term.Ready]
    refine ⟨(literal (v:=i) (by omega)).ok, ?_,?_⟩
    · change SafeIndex (inputWords n) (i:ℤ)
      exact ⟨by omega,by omega⟩
    · change (x.tape n (i:ℤ).toNat).natAbs ≤ w
      rw [Int.toNat_natCast,hc];omega
  · simp [header,Term.val,imm,hc]

theorem Reads.pos {lane reg i : ℕ} {z : ℤ} (hl : lane ≤ 4) (hr : reg < 12)
    (hw : directWords n ≤ w) (hi : i < n) (hm : m reg = i)
    (hz : x.tape n ((lane*n+i)+4) = z) (hs : z.natAbs ≤ w) :
    Reads x n w m (readPos lane reg) z := by
  have hs' := hw
  unfold directWords at hs'
  have le : lane*n ≤ 4*n := Nat.mul_le_mul_right _ hl
  have ptr : Reads x n w m (plus (plus (times (imm lane) (header 0)) (.reg reg)) (imm 4))
      (↑(lane*n+i+4)) := by
    push_cast
    apply Reads.add _ (Reads.literal (by omega)) (by omega)
    apply Reads.add _ (Reads.reg hr hm (by omega)) (by omega)
    exact Reads.scale (Reads.literal (by omega)) (Reads.head (by decide) hw le_rfl rfl) (by omega)
  constructor
  · refine ⟨ptr.ok, ?_, ?_⟩
    · change SafeIndex (inputWords n) (Term.val (x.tape n) m _)
      rw [ptr.val]
      unfold SafeIndex inputWords
      omega
    · change (x.tape n (Term.val (x.tape n) m _).toNat).natAbs ≤ w
      rw [ptr.val,Int.toNat_natCast,hz]; exact hs
  · rw [readPos,Term.val,ptr.val,Int.toNat_natCast,hz]

theorem comparison {i : Fin x.a} {j : Fin x.b} {k : Fin x.c}
    (hx : Admissible x n κ h) (hw : Wide κ h n w)
    (hi : m 3 = i.val) (hj : m 4 = j.val) (hk : m 2 = k.val) :
    Reads x n w m diff (x.A i+x.B j-x.C k) := by
  have a := hx.valuesA i
  have b := hx.valuesB j
  have c := hx.valuesC k
  have hv := hw.values
  have r := Reads.pos (lane:=0) (by decide) (by decide : 3 < 12) hw.control
    (i.isLt.trans_le hx.lengthA) hi (by simpa using hx.tapeA i) (by omega)
  have s := Reads.pos (lane:=2) (by decide) (by decide : 4 < 12) hw.control
    (j.isLt.trans_le hx.lengthB) hj (hx.tapeB j) (by omega)
  have t := Reads.pos (lane:=4) (by decide) (by decide : 2 < 12) hw.control
    (k.isLt.trans_le hx.lengthC) hk (hx.tapeC k) (by omega)
  have u := r.add s (by omega)
  have he : diff.val (x.tape n) m = x.A i + x.B j - x.C k := by
    rw [diff,Term.val,u.val,t.val];rfl
  refine ⟨⟨u.ok,t.ok,?_⟩,he⟩
  change (diff.val (x.tape n) m).natAbs ≤ w
  rw [he];omega

end Word3.Direct
