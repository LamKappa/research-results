import Word3.RankFlagRead

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Packed Partition
variable {p k s w a b c : ℕ} [hp : Fact p.Prime] {J : Job p k} {P : J.Final} {m : Store}

def locate (k : ℕ) : List Instr :=
  [.bin 6 .mul 3 (header k+25),.bin 6 .add 6 4,
   .bin 6 .mul 6 (header k+26),.bin 6 .add 6 5,.bin 6 .add 24 6]

theorem locate_run (I : Store) (r : ℕ) (reg : J.Regions s w) (room : J.tmp+J.power ≤ s)
    (ha : a < p^J.h) (hb : b < p^J.l) (hc : c < p^J.t)
    (h3 : m 3 = a) (h4 : m 4 = b) (h5 : m 5 = c)
    (hD : m (header k+25) = ↑(p^J.l)) (hT : m (header k+26) = ↑(p^J.t))
    (ht : m 24 = J.tmp) :
    ∃ out, Run I r s w (block (locate k)) m out 86 ∧
      out 6 = ↑(J.tmp+J.combine a b c) ∧ ∀ j, j ≠ 6 → out j = m j := by
  have ord := reg.order
  have hi := joint_bound ha hb
  have hu : p^J.h*p^J.l ≤ J.power := by rw [← pow_add];exact J.powers.2.2.2
  have he := combination (J := J) ha hb hc
  unfold combine at he
  let vs : List ℤ := [↑(a*p^J.l),↑(a*p^J.l+b),↑((a*p^J.l+b)*p^J.t),
    ↑((a*p^J.l+b)*p^J.t+c),↑(J.tmp+((a*p^J.l+b)*p^J.t+c))]
  have ok : Ready I r s w m (locate k) vs := by
    simp only [Ready,vs,locate,Instr.value,Instr.access,Instr.dest,Op.eval,Ram.set,
      show header k+26 ≠ 6 by omega,Nat.reduceEqDiff,↓reduceIte,h3,h4,h5,hD,hT,ht,
      Int.natAbs_natCast,← Int.natCast_mul,← Int.natCast_add,true_and,and_true]
    omega
  exact ⟨_,block_run ok,rfl,fun _ hj => after_fixed (by simp [locate,Fixed];omega) _ _⟩

def lookup (k : ℕ) : Code :=
  .seq (labelTriple k) (.seq (block (locate k)) (.atom (.load 7 6)))

theorem lookup_run (I : Store) (r : ℕ) (reg : J.Regions s w) (room : J.tmp+J.power ≤ s)
    (state : J.State J.l J.t P m) {i : Fin J.total} (hm : m 2 = i.val)
    {x v : ℕ} (hx : J.fullKey P (J.all i) = x)
    (hv : m (J.tmp+x) = v) (hw : v ≤ w) :
    ∃ out, Run I r s w (lookup k) m out 205 ∧ out 6 = ↑(J.tmp+x) ∧ out 7 = v ∧
      ∀ j, j < 3 ∨ 7 < j → out j = m j := by
  have ord := reg.order
  have hi : x < J.power := hx ▸ key_bound (J := J) (P := P) (J.all i)
  obtain ⟨u,ru,h3,h4,h5,fu⟩ := triple_run I r reg (by omega) state hm
  obtain ⟨v₀,rv,h6,fv⟩ := locate_run I r reg room (pack_lt _) (pack_lt _) (pack_lt _)
    h3 h4 h5 ((fu _ (by omega)).trans state.counts.dsize)
    ((fu _ (by omega)).trans state.counts.tsize) ((fu _ (by decide)).trans state.fixed.directory.scratch)
  change v₀ 6 = ↑(J.tmp+J.fullKey P (J.all i)) at h6
  rw [hx] at h6
  have read : v₀ (J.tmp+x) = v :=
    (fv _ (by omega)).trans ((fu _ (by omega)).trans hv)
  have rr : Run I r s w (.atom (.load 7 6)) v₀ (set v₀ 7 v) 16 :=
    atom_value (i := .load 7 6) (z := v) (by simp only [Instr.access,h6,Int.toNat_natCast];omega)
      (by rw [Instr.value,h6,Int.toNat_natCast,read]) (read_nat hw)
  exact ⟨_,.seq ru (.seq rv rr),(set_ne _ _ (by decide)).trans h6,set_same _ _ _,
    fun j hj => (set_ne _ _ (by omega)).trans ((fv _ (by omega)).trans (fu _ (by omega)))⟩

end Word3.Rank.Deploy.Job
