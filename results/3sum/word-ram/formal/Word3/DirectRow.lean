import Word3.DirectLoops

namespace Word3.Direct
open Ram

variable {x : Instance} {n κ h w j : ℕ} {m : Store} {k : Fin x.c}

def four (m : Store) (b : ℕ) : Select.Row :=
  ⟨m b, m (b+1), m (b+2), m (b+3)⟩

theorem Acc.done (a : Acc x (hits x k 0 0) m) : Select.row x k (four m 5) := by
  refine ⟨a.count.trans (Direct.count _), a.weight.trans (Direct.weight _), ?_⟩
  rcases a.pos with ⟨he,hl,hr⟩|⟨p,hp,hl,hr⟩
  · have h0 := Direct.count k
    rw [he] at h0
    have hne : x.pairs k = [] := by simpa using h0.symm
    rw [ite_eq_left hne]
    exact ⟨hl,hr⟩
  · have he := (mem.mp hp).1
    have hne : x.pairs k ≠ [] := fun h => (Instance.empty_iff x k).mp h ⟨p.1,p.2,he⟩
    rw [ite_eq_right hne]
    exact ⟨p.1,p.2,he,hl,hr⟩

theorem Acc.fits (a : Acc x (hits x k 0 0) m) (hx : Admissible x n κ h)
    (hw : Wide κ h n w) (j : ℕ) (hj : j < 4) : (m (5+j)).natAbs ≤ w := by
  have hc := (count_le hx (hits x k 0 0)).trans hw.counts
  have hs := (weight_le hx (hits x k 0 0)).trans hw.sums
  have hab := hx.lengthA
  have hbb := hx.lengthB
  have hl := hw.control
  unfold directWords at hl
  have hv : (m 7).natAbs ≤ w ∧ (m 8).natAbs ≤ w := by
    rcases a.pos with ⟨_,u,v⟩|⟨p,_,u,v⟩
    · rw [u,v];omega
    · rw [u,v]
      have h₁ := p.1.isLt
      have h₂ := p.2.isLt
      omega
  rcases (show 5+j=5 ∨ 5+j=6 ∨ 5+j=7 ∨ 5+j=8 by omega) with e|e|e|e
  · rw [e,a.count,Int.natAbs_natCast]; exact hc
  · rw [e,a.weight]; exact hs
  · rw [e]; exact hv.1
  · rw [e]; exact hv.2

theorem length_read (hx : Admissible x n κ h) (hw : Wide κ h n w) (m : Store) :
    Reads x n w m resultSize ((4*x.c:ℕ):ℤ) := by
  have hh := hx.lengthC
  have hw' := hw.control
  unfold directWords at hw'
  rw [Nat.cast_mul]
  exact (Reads.literal (by omega : 4 ≤ w)).scale
    (Reads.head (by decide) hw.control hx.lengthC rfl) (by omega)

theorem base_read (hx : Admissible x n κ h) (hw : Wide κ h n w) (m : Store) :
    Reads x n w m resultBase (start x) := by
  have hh := hx.lengthC
  have hw' := hw.control
  unfold directWords at hw'
  unfold start
  rw [Nat.cast_add]
  exact (length_read hx hw m).add (Reads.literal (by omega)) (by omega)

abbrev ptr (x : Instance) (k : Fin x.c) := start x + 4*k.val

theorem ptr_read (hx : Admissible x n κ h) (hw : Wide κ h n w)
    (hk : m 2 = k.val) (hj : j < 4) :
    Reads x n w m (atRow j) ((ptr x k+j:ℕ):ℤ) := by
  have hh := hx.lengthC
  have hw' := hw.control
  unfold directWords at hw'
  unfold ptr
  rw [Nat.add_assoc,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  refine (base_read hx hw m).add ?_ (by unfold start; omega)
  refine Reads.add ?_ (Reads.literal (by omega)) (by omega)
  exact (Reads.literal (by omega : 4 ≤ w)).scale (Reads.reg (by decide) hk (by omega)) (by omega)

theorem report_run (hx : Admissible x n κ h) (hw : Wide κ h n w)
    (hk : m 2 = k.val) (hj : j < 4) {v : ℤ} (he : m (5+j) = v) (hv : v.natAbs ≤ w) :
    tmp.Realizes (box x n w) (report j) m (Ram.set m (ptr x k + j) v) 450 := by
  have h := ptr_read hx hw hk hj
  have r : Reads x n w m (.reg (5+j)) v := Reads.reg (by omega) he hv
  have hs : tmp.span (box x n w) (max (atRow j).height ((Term.reg (5+j)).height+1)) := by
    simp [tmp,Temp.span,box,device,directWords,atRow,resultBase,resultSize,
      plus,times,header,Term.height,imm];omega
  have hidx : SafeIndex (box x n w).words ((atRow j).val (box x n w).input m) := by
    change SafeIndex (directWords n) ((atRow j).val (x.tape n) m)
    rw [h.val]
    have := hx.lengthC
    unfold SafeIndex directWords ptr start
    omega
  have g := tmp.store_ok h.ok r.ok hs hidx
  change tmp.Realizes _ _ _ (Ram.set m ((atRow j).val (x.tape n) m).toNat
    ((Term.reg (5+j)).val (x.tape n) m)) _ at g
  rw [h.val,r.val, Int.toNat_natCast] at g
  exact g.le (by simp [Term.charge,atRow,plus,times,imm,resultBase,resultSize,header])

end Word3.Direct
