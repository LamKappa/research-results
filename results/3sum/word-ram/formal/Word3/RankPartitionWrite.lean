import Word3.RankPartitionStep

namespace Word3.Rank.Partition
open Word3.Ram DotRam
variable {a b i j n p k v o s w c acc : ℕ} {m u : Store}

theorem remember_run (I : Store) (r : ℕ)
    (ha : 22 ≤ a) (ho : a < o) (ho' : o < s) (hv : v ≤ w)
    (hm : Reg m p b i j (n+1) o acc) (hptr : m 17 = a)
    (hzero : m 18 = 0 → v = n) (hpos : m 18 ≠ 0 → m a = v) :
    ∃ out, Run I r s w remember m out 53 ∧ Reg out p b i j (n+1) o acc ∧
      out a = v ∧ out o = v ∧ preserve m out ∧
      ∀ t, 22 ≤ t → t ≠ a → t ≠ o → out t = m t := by
  let x := set m 19 v
  let y := set x a v
  let z := set y o v
  have r₁ : Run I r s w (.test 18 (.atom (.bin 19 .sub 4 16)) (.atom (.load 19 17))) m x 19 := by
    apply Run.test (by omega)
    split
    · rename_i he
      exact atom_value (i := .bin 19 .sub 4 16) (z := ↑v)
        (by simp [Instr.access];omega) (by rw [Instr.value,hm.left,hm.one,Op.eval,hzero he];omega)
        (by rw [Int.natAbs_natCast];omega)
    · rename_i hn
      exact atom_value (i := .load 19 17) (z := ↑v)
        (by simp [Instr.access,hptr];omega) (by rw [Instr.value,hptr,Int.toNat_natCast,hpos hn])
        (by rw [Int.natAbs_natCast];omega)
  have h17 : x 17 = a := (set_ne _ _ (by decide)).trans hptr
  have r₂ : Run I r s w (.atom (.store 17 19)) x y 16 := by
    have hr := atom_value (I := I) (m := x) (s := s) (r := r) (w := w)
      (i := .store 17 19) (z := ↑v)
      (by simp [Instr.access,h17];omega) (by rw [Instr.value];exact set_same _ _ _)
      (by rw [Int.natAbs_natCast];omega)
    simpa only [Instr.dest,h17,Int.toNat_natCast] using hr
  have h20 : y 20 = o := (set_ne _ _ (by omega)).trans ((set_ne _ _ (by decide)).trans hm.output)
  have h19 : y 19 = v := (set_ne _ _ (by omega)).trans (set_same _ _ _)
  have r₃ : Run I r s w (.atom (.store 20 19)) y z 16 := by
    have hr := atom_value (I := I) (m := y) (s := s) (r := r) (w := w)
      (i := .store 20 19) (z := ↑v)
      (by simp [Instr.access,h20];omega) h19 (by rw [Int.natAbs_natCast];omega)
    simpa only [Instr.dest,h20,Int.toNat_natCast] using hr
  have same (t) (ht : t ≠ 19) (ht' : t ≠ a) (ht'' : t ≠ o) : z t = m t :=
    (set_ne _ _ ht'').trans ((set_ne _ _ ht').trans (set_ne _ _ ht))
  have low (t) (h : t ≤ 20) (h' : t ≠ 19) : z t = m t := same _ h' (by omega) (by omega)
  exact ⟨z,.seq r₁ (.seq r₂ r₃),
    ⟨(low _ (by decide) (by decide)).trans hm.score,(low _ (by decide) (by decide)).trans hm.tag,
     (low _ (by decide) (by decide)).trans hm.row,(low _ (by decide) (by decide)).trans hm.left,
     (low _ (by decide) (by decide)).trans hm.base,(low _ (by decide) (by decide)).trans hm.prime,
     (low _ (by decide) (by decide)).trans hm.one,(low _ (by decide) (by decide)).trans hm.output⟩,
    (set_ne _ _ ho.ne).trans (set_same _ _ _),set_same _ _ _,fun t _ h => low _ (by omega) (by omega),
    fun t ht => same t (by omega)⟩

theorem further_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (hi : i < s) (hj : j < s) (ho : 22 ≤ o) (ho' : o < s) (hn : n ≤ w)
    (h : Reg m p b i j (n+1) o acc) :
    ∃ out, Run I r s w further m out 67 ∧ Reg out p b (i+1) (j+1) n (o+1) acc ∧
      preserve m out ∧ ∀ t, 22 ≤ t → out t = m t := by
  let x := set m 2 (↑(i+1) : ℤ)
  let y := set x 3 (↑(j+1) : ℤ)
  let z := set y 20 (↑(o+1) : ℤ)
  let q := set z 4 n
  have r₁ : Run I r s w (.atom (.bin 2 .add 2 16)) m x 16 :=
    atom_value (i := .bin 2 .add 2 16) (z := ↑(i+1)) (by simp [Instr.access];omega)
      (by rw [Instr.value,h.tag,h.one,Op.eval];omega) (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 3 .add 3 16)) x y 16 :=
    atom_value (i := .bin 3 .add 3 16) (z := ↑(j+1)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,x,Ram.set,h.row,h.one]) (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.bin 20 .add 20 16)) y z 16 :=
    atom_value (i := .bin 20 .add 20 16) (z := ↑(o+1)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,y,x,Ram.set,h.output,h.one]) (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.bin 4 .sub 4 16)) z q 16 :=
    atom_value (i := .bin 4 .sub 4 16) (z := ↑n) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,z,y,x,Ram.set,h.left,h.one]) (by rw [Int.natAbs_natCast];omega)
  have same (t) (ht : 5 ≤ t) (hne : t ≠ 20) : q t = m t :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ hne).trans
      ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))))
  refine ⟨q,.seq r₁ (.seq r₂ (.seq r₃ r₄)),?_,fun _ hl hu => same _ hl (by omega),
    fun t ht => same t (by omega) (by omega)⟩
  constructor <;> simp [q,z,y,x,Ram.set,h.score,h.base,h.prime,h.one]

theorem item_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (hi : 22 ≤ i) (hj : 22 ≤ j) (hi' : i < s) (hj' : j < s)
    (hb : 22 ≤ b) (ha : a = slot b (k*p+v)) (ho : a+1 < o) (ho' : o < s)
    (hk : k ≤ w) (hn : n ≤ w) (hold : m i = ↑k) (hnew : m j = ↑v)
    (hc : m a = ↑c) (hc' : c+1 ≤ w) (hacc : acc+2*c ≤ w)
    (hm : Reg m p b i j (n+1) o acc)
    {id : ℕ} (hid : id ≤ w) (hzero : c=0 → id=n) (hpos : 0<c → m (a+1) = id) :
    ∃ out, Run I r s w item m out 325 ∧
      Reg out p b (i+1) (j+1) n (o+1) (acc+2*c) ∧ out a = ↑(c+1) ∧
      out (a+1) = id ∧ out o = id ∧ preserve m out ∧ sameExcept m out a o := by
  have hbase : 22 ≤ a := by rw [ha];unfold slot;omega
  obtain ⟨u,r₁,g₁,ptr,f₁,p₁⟩ := locate_run I r hs hi hj hi' hj' hk hold hnew
    (by rw [← ha];omega) hm
  rw [← ha] at ptr
  obtain ⟨x,r₂,g₂,ptr',count,write,f₂,p₂⟩ := increment_run I r hs hbase (by omega)
    ((p₁ _ hbase).trans hc) hc' hacc ptr g₁
  have hid' (h : x 18 ≠ 0) : x (a+1) = id :=
    (p₂ _ (by omega) (by omega)).trans ((p₁ _ (by omega)).trans (hpos (by omega)))
  obtain ⟨y,r₃,g₃,rep,res,f₃,p₃⟩ := remember_run I r (by omega) ho ho' hid g₂ ptr'
    (fun h => hzero (by omega)) hid'
  obtain ⟨z,r₄,g₄,f₄,p₄⟩ := further_run I r hs hi' hj' (by omega) ho' hn g₃
  refine ⟨z,.seq r₁ (.seq r₂ (.seq r₃ r₄)),g₄,?_,?_,?_,
    ((f₁.trans f₂).trans f₃).trans f₄,?_⟩
  · exact (p₄ _ hbase).trans ((p₃ _ hbase (by omega) (by omega)).trans write)
  · exact (p₄ _ (by omega)).trans rep
  · exact (p₄ _ (by omega)).trans res
  intro t ht hne hne' ho
  exact (p₄ _ ht).trans ((p₃ _ ht hne' ho).trans ((p₂ _ ht hne).trans (p₁ _ ht)))

end Word3.Rank.Partition
