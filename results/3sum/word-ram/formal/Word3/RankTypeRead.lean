import Word3.RankWeighted

/-! Project an original digit vector on a base-d tuple without a
length-dependent register file. The low digit of the tuple selects the
last coordinate. The low digit of the result has the same order. -/

namespace Word3.Rank.Deploy.TypeRead
open Word3.Ram DotRam Packed BinData Finset
variable {p d k s w a t q v : ℕ} [hp : Fact p.Prime] {hd : 0 < d} {m : Store}

def value (hd : 0 < d) (x : Dig p d) (k t : ℕ) :=
  pack (x ∘ digits hd k t)

omit hp in
theorem value_step (hd : 0 < d) (x : Dig p d) (k t : ℕ) :
    value hd x (k+1) t = value hd x k (t/d)*p +
      (x ⟨t%d,Nat.mod_lt _ hd⟩).val := by
  have hl : digits hd (k+1) t (Fin.last k) =
      (⟨t%d,Nat.mod_lt _ hd⟩ : Fin d) := Fin.ext (digits_last hd t)
  unfold value pack
  rw [Fin.sum_univ_castSucc,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply,digits_init,Fin.val_castSucc]
    rw [show k+1-1-i.val = k-1-i.val+1 by omega,pow_succ,mul_assoc]
  simp [hl]

def extract : List Instr :=
  [.bin 14 .mod 1 45,.bin 14 .add 0 14,.load 14 14,.bin 14 .mul 14 2,
   .bin 3 .add 14 3,.bin 2 .mul 2 4,.bin 1 .div 1 45]

def readType : ℕ → Code
  | 0 => .skip
  | k+1 => .seq (block extract) (readType k)

structure Reg (m : Store) (p d a t q v : ℕ) : Prop where
  base : m 0 = a
  ordinal : m 1 = t
  weight : m 2 = q
  acc : m 3 = v
  prime : m 4 = p
  dim : m 45 = d

def fixed (m u : Store) := ∀ i, (5 ≤ i ∧ i < 14) ∨ 15 ≤ i → u i = m i

theorem extract_run (I : Store) (r : ℕ) (hs : s ≤ w) (ha : 60 ≤ a) (he : a+d ≤ s)
    (ht : t ≤ w) (hv : v < q) (hw : q*p ≤ w)
    (x : Dig p d) (reg : Reg m p d a t q v) (mem : Block m a x) :
    let y := (x ⟨t%d,Nat.mod_lt _ hd⟩).val
    ∃ out, Run I r s w (block extract) m out 120 ∧
      Reg out p d a (t/d) (q*p) (y*q+v) ∧ fixed m out := by
  let i : Fin d := ⟨t%d,Nat.mod_lt _ hd⟩
  let y := (x i).val
  have hy : y < p := ZMod.val_lt _
  have hb : y*q+v < q*p := by
    rw [mul_comm q p]
    exact Partition.joint_bound hy hv
  have pp : p ≤ w := (Nat.le_mul_of_pos_left _ (by omega : 0 < q)).trans hw
  have hm : m (a+t%d) = y := mem i
  have hti := Nat.mod_lt t hd
  have htd := Nat.div_le_self t d
  let vs : List ℤ := [↑(t%d),↑(a+t%d),y,↑(y*q),↑(y*q+v),↑(q*p),↑(t/d)]
  have ok : Ready I r s w m extract vs := by
    simp only [Ready,extract,vs,Instr.value,Instr.access,Instr.dest,Op.eval,Ram.set,
      Nat.reduceEqDiff,↓reduceIte,reg.base,reg.ordinal,reg.weight,reg.acc,reg.prime,reg.dim,
      ite_eq_right (show (d : ℤ) ≠ 0 by omega),← Int.natCast_add,← Int.natCast_mul,
      ← Int.natCast_emod,← Int.natCast_ediv,Int.toNat_natCast,
      show a+t%d ≠ 14 by omega,hm,Int.natAbs_natCast,true_and,and_true]
    omega
  refine ⟨_,block_run ok,⟨reg.base,rfl,rfl,rfl,reg.prime,reg.dim⟩,?_⟩
  exact fun _ hi => after_fixed (by simp [extract,Fixed];omega) _ _

theorem readType_run (I : Store) (r : ℕ) (hs : s ≤ w) (ha : 60 ≤ a) (he : a+d ≤ s)
    (ht : t ≤ w) (hv : v < q) (hw : q*p^k ≤ w)
    (x : Dig p d) (reg : Reg m p d a t q v) (mem : Block m a x) (hd : 0 < d) :
    ∃ out, Run I r s w (readType k) m out (k*121+1) ∧
      out 3 = ↑(value hd x k t*q+v) ∧ out 0 = a ∧ fixed m out := by
  induction k generalizing t q v m with
  | zero => exact ⟨m,.skip,by simpa [value,pack] using reg.acc,reg.base,fun _ _ => rfl⟩
  | succ k ih =>
    let y := (x ⟨t%d,Nat.mod_lt _ hd⟩).val
    have hy : y < p := ZMod.val_lt _
    have hn : y*q+v < q*p := by rw [mul_comm q p];exact Partition.joint_bound hy hv
    rw [pow_succ',← mul_assoc] at hw
    have hh : q*p ≤ w := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.out.pos)).trans hw
    obtain ⟨u,ru,reg',fu⟩ := extract_run (hd := hd) I r hs ha he ht hv hh x reg mem
    have mem' : Block u a x := fun i => (fu _ (by omega)).trans (mem i)
    obtain ⟨out,rr,read,base,frame⟩ :=
      ih ((Nat.div_le_self _ _).trans ht) hn hw reg' mem'
    rw [show (k+1)*121+1 = 120+(k*121+1)+1 by omega]
    refine ⟨_,.seq ru rr,?_,base,fun _ hi => (frame _ hi).trans (fu _ hi)⟩
    rw [read,value_step]
    unfold y
    apply congrArg (Nat.cast : ℕ → ℤ)
    ring

end Word3.Rank.Deploy.TypeRead
