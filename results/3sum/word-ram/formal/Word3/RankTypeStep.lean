import Word3.RankTypeRead

namespace Word3.Rank.Deploy.TypeRead
open Word3.Ram DotRam BatchRam
variable {p d k s w a b n t : ℕ} [hp : Fact p.Prime] {m : Store}

def start (p : ℕ) : List Instr := [.copy 1 18,.const 2 1,.const 3 0,.const 4 p]

def later : List Instr :=
  [.bin 0 .add 0 45,.bin 15 .add 15 17,.bin 16 .sub 16 17]

def oneType (p k : ℕ) : Code :=
  .seq (block (start p)) <| .seq (readType k) <| Raw.next (.store 15 3) (block later)

structure Next (m : Store) (d a b n t : ℕ) : Prop where
  row : m 0 = a
  dst : m 15 = b
  left : m 16 = n
  one : m 17 = 1
  ordinal : m 18 = t
  width : m 45 = d

def preserved (m u : Store) (b n : ℕ) :=
  ∀ i, (5 ≤ i ∧ i < 14) ∨ 17 ≤ i → i < b ∨ b+n ≤ i → u i = m i

theorem oneType_run (I : Store) (r : ℕ) (hs : s ≤ w) (hd : 0 < d)
    (ha : 60 ≤ a) (he : a+d ≤ b) (hb : b < s) (ht : t ≤ w)
    (hn : n ≤ w) (hw : p^k ≤ w) (hw' : p ≤ w)
    (x : Dig p d) (reg : Next m d a b (n+1) t) (mem : Block m a x) :
    ∃ out, Run I r s w (oneType p k) m out (k*121+141) ∧
      Next out d (a+d) (b+1) n t ∧ out b = ↑(value hd x k t) ∧ preserved m out b 1 := by
  let vs : List ℤ := [t,1,0,p]
  have ok : Ready I r s w m (start p) vs := by
    simp [Ready,start,vs,Instr.value,Instr.access,reg.ordinal]
    omega
  let u := after m (start p) vs
  have fu (i) (hi : 5 ≤ i) : u i = m i := after_fixed (by simp [start,Fixed];omega) _ _
  have current : Reg u p d a t 1 0 := ⟨reg.row,rfl,rfl,rfl,rfl,reg.width⟩
  have mem' : Block u a x := fun i => (fu _ (by omega)).trans (mem i)
  obtain ⟨v,rv,res,row,fv⟩ := readType_run (k := k) I r hs ha (by omega) ht
    (by decide : 0 < 1) (by simpa using hw) x current mem' hd
  rw [mul_one,Nat.add_zero] at res
  have keep (i) (hi : (5 ≤ i ∧ i < 14) ∨ 15 ≤ i) : v i = m i :=
    (fv _ hi).trans (fu _ (by omega))
  have dst := (keep 15 (by decide)).trans reg.dst
  let z := set v b (value hd x k t)
  have wr : Run I r s w (.atom (.store 15 3)) v z 16 := by
    have rr := atom_value (I := I) (r := r) (s := s) (w := w) (m := v)
      (i := .store 15 3) (z := ↑(value hd x k t))
      (by simp only [Instr.access,dst,Int.toNat_natCast];omega) res
      (read_nat ((Packed.pack_lt _).le.trans hw))
    simpa only [Instr.dest,dst,Int.toNat_natCast] using rr
  have low (i) (hi : 15 ≤ i) (hu : i ≤ 45) : z i = m i :=
    (set_ne _ _ (by omega)).trans (keep _ (by omega))
  have h₀ : z 0 = a := (set_ne _ _ (by omega)).trans row
  let vals : List ℤ := [↑(a+d),↑(b+1),n]
  have h₂ : Ready I r s w z later vals := by
    simp only [Ready,later,vals,Instr.access,Instr.value,Instr.dest,Ram.set,Op.eval,Nat.reduceEqDiff,
      ↓reduceIte,h₀,low 15 (by decide) (by decide),low 16 (by decide) (by decide),
      low 17 (by decide) (by decide),low 45 (by decide) (by decide),reg.width,reg.one,reg.left,
      reg.dst,Int.natAbs_natCast,← Int.natCast_add,true_and,and_true]
    omega
  have run := Run.seq (block_run ok) (Run.seq rv (Run.seq wr (block_run h₂)))
  have late (i) (hi : (5 ≤ i ∧ i < 14) ∨ 17 ≤ i) :
      after z later vals i = z i := after_fixed (by simp [later,Fixed];omega) _ _
  refine ⟨_,run_lift run (by simp [start,later];omega),⟨rfl,rfl,rfl,?_,?_,?_⟩,
    (late _ (by omega)).trans (set_same _ _ _),fun i hi hu =>
      (late i hi).trans ((set_ne _ _ (by omega)).trans (keep _ (by omega)))⟩
  all_goals
    apply Eq.trans ((late _ (by decide)).trans (low _ (by decide) (by decide)))
    first | exact reg.one | exact reg.ordinal | exact reg.width

end Word3.Rank.Deploy.TypeRead
