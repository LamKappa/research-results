import Word3.RankCache

/-! Convert each representative's original side index to the concatenated
projection index. The input lists and the existing projection arrays are
read-only during the conversion. -/

namespace Word3.Rank.Deploy
open Word3.Ram Carry Collision
variable {p k s w j n cnt a b c d : ℕ} [hp : Fact p.Prime] {J : Job p k} {m u v : Store}

def copyA (k : ℕ) : List Instr :=
  [.const 0 (reps k),.const 1 0,.copy 2 26,.copy 3 27]
def copyB (k : ℕ) : List Instr :=
  [.const 0 (reps k),.bin 0 .add 0 (header k+15),.copy 1 (header k+16),.copy 2 29,.copy 3 30]
def copyC (k : ℕ) : List Instr :=
  [.const 0 (reps k),.bin 0 .add 0 (header k+15),.bin 0 .add 0 (header k+15),
    .bin 1 .add (header k+16) (header k+17),.copy 2 32,.copy 3 33]

def convert (ins : List Instr) := Code.seq (block ins) (line false)

def moved (a : ℕ) {l : ℕ} (v : Fin l → ℤ) := fun i => a+primaryIndex v i

theorem convert_run (I : Store) (r : ℕ) (hs : s ≤ w)
    {xs : Fin d → ℤ} (h : Primaries m cnt a xs)
    (ha : 22 ≤ a) (hab : a+d ≤ b) (hb : b+d ≤ s) (hc : c+d ≤ w)
    {ins : List Instr} {vals : List ℤ} (hr : Ready I r s w m ins vals)
    (he : ∀ i, 5 ≤ i → after m ins vals i = m i)
    (e0 : after m ins vals 0 = a) (e1 : after m ins vals 1 = c)
    (e2 : after m ins vals 2 = b) (e3 : after m ins vals 3 = ↑(primaries xs).length) :
    ∃ out t, Run I r s w (convert ins) m out t ∧ t ≤ ins.length*17+d*139+22 ∧
      Partition.data out b (unique xs) (moved c xs) ∧ outside m out b d := by
  let q := after m ins vals
  have src (i) (hi : i < (primaries xs).length) :
      q (a+i) = ↑((primaries xs).get ⟨i,hi⟩).val :=
    (he _ (by omega)).trans (h.2 ⟨i,hi⟩)
  have hl := primaries_length xs
  have hsafe (i) (hi : i < (primaries xs).length) :
      Allowed false (q (a+i)) (q (b+i)) c w := by
    rw [src i hi]
    constructor
    · rw [Int.natAbs_natCast];omega
    · simp
    · simp
    · rw [mix,ite_eq_right (by decide : ¬false = true),← Int.natCast_add,Int.natAbs_natCast]
      omega
  obtain ⟨out,t,run,ht,hval,hf⟩ := line_run I r hs ha (by omega) (by omega) (by omega)
    (Or.inl (by omega)) e0 e1 e2 e3 hsafe
  refine ⟨out,_,.seq (block_run hr) run,by omega,?_,?_⟩
  · intro i
    have hi : i.val < (primaries xs).length := by simpa [unique] using i.isLt
    have he' := primaries_data h i
    have ha' := (he (a+i.val) (by omega)).trans he'
    rw [hval _ hi,ha',moved,mix]
    simp [add_comm]
  intro i hi hout
  exact (hf _ hi (by omega)).trans (he _ (by omega))

namespace Job

structure Offsets (J : Job p k) (m : Store) : Prop where
  left : Partition.data m J.positions (unique J.x.A) (moved 0 J.x.A)
  right : Partition.data m (J.positions+J.n) (unique J.x.B) (moved J.x.a J.x.B)
  target : Partition.data m (J.positions+2*J.n) (unique J.x.C) (moved (J.x.a+J.x.b) J.x.C)

theorem convert_A (I : Store) (r : ℕ) (h : J.Cache m) (valid : J.Valid)
    (reg : J.Regions s w) :
    ∃ out t, Run I r s w (convert (copyA k)) m out t ∧ t ≤ J.x.a*139+124 ∧
      Partition.data out J.positions (unique J.x.A) (moved 0 J.x.A) ∧
      outside m out J.positions J.x.a := by
  let vals : List ℤ := [reps k,0,J.positions,↑(primaries J.x.A).length]
  have ord := reg.order
  have he := reg.re
  have hp := reg.posEnd
  have hx := valid.admissible.lengthA
  have := primaries_length J.x.A
  have hr : Ready I r s w m (copyA k) vals := by
    simp only [↓reduceIte,Nat.reduceEqDiff,Int.natAbs_natCast,true_and,and_true,Ready,copyA,vals,Instr.access,Instr.dest,Instr.value,Ram.set,h.directory.aPos,
      h.directory.aCount]
    omega
  obtain ⟨out,t,run,ht,hv,hf⟩ := convert_run I r reg.short h.inputs.1.left (by omega)
    (b := J.positions) (c := 0) (by omega) (by omega) (by omega) hr
    (fun i hi => after_fixed (by simp [copyA,Fixed];omega) _ _)
    (by simp [after,copyA,vals,Instr.dest,Ram.set]) (by simp [after,copyA,vals,Instr.dest,Ram.set])
    (by simp [after,copyA,vals,Instr.dest,Ram.set]) (by simp [after,copyA,vals,Instr.dest,Ram.set])
  exact ⟨out,t,run,by simp [copyA] at ht;omega,hv,hf⟩

theorem convert_B (I : Store) (r : ℕ) (h : J.Cache m) (valid : J.Valid)
    (reg : J.Regions s w) :
    ∃ out t, Run I r s w (convert (copyB k)) m out t ∧ t ≤ J.x.b*139+124 ∧
      Partition.data out (J.positions+J.n) (unique J.x.B) (moved J.x.a J.x.B) ∧
      outside m out (J.positions+J.n) J.x.b := by
  let vals : List ℤ := [reps k,↑(reps k+J.n),J.x.a,↑(J.positions+J.n),
    ↑(primaries J.x.B).length]
  have ord := reg.order
  have he := reg.re
  have hp := reg.posEnd
  have hx := valid.admissible.lengthA
  have hy := valid.admissible.lengthB
  have := primaries_length J.x.B
  have hr : Ready I r s w m (copyB k) vals := by
    simp only [↓reduceIte,Nat.reduceEqDiff,Op.eval,Int.natAbs_natCast,true_and,and_true,Ready,copyB,vals,Instr.access,Instr.dest,Instr.value,Ram.set,h.directory.bPos,
      h.directory.bCount,h.saved.n,h.saved.a]
    omega
  obtain ⟨out,t,run,ht,hv,hf⟩ := convert_run I r reg.short h.inputs.1.right (by omega)
    (b := J.positions+J.n) (c := J.x.a) (by omega) (by omega) (by omega) hr
    (fun i hi => after_fixed (by simp [copyB,Fixed];omega) _ _)
    (by simp [after,copyB,vals,Instr.dest,Ram.set]) (by simp [after,copyB,vals,Instr.dest,Ram.set])
    (by simp [after,copyB,vals,Instr.dest,Ram.set]) (by simp [after,copyB,vals,Instr.dest,Ram.set])
  exact ⟨out,t,run,by simp [copyB] at ht;omega,hv,hf⟩

theorem convert_C (I : Store) (r : ℕ) (h : J.Cache m) (valid : J.Valid)
    (reg : J.Regions s w) :
    ∃ out t, Run I r s w (convert (copyC k)) m out t ∧ t ≤ J.x.c*139+124 ∧
      Partition.data out (J.positions+2*J.n) (unique J.x.C) (moved (J.x.a+J.x.b) J.x.C) ∧
      outside m out (J.positions+2*J.n) J.x.c := by
  let vals : List ℤ := [reps k,↑(reps k+J.n),↑(reps k+2*J.n),↑(J.x.a+J.x.b),↑(J.positions+2*J.n),
    ↑(primaries J.x.C).length]
  have ord := reg.order
  have he := reg.re
  have hp := reg.posEnd
  have hx := valid.admissible.lengthA
  have hz := valid.admissible.lengthC
  have hy := valid.admissible.lengthB
  have := primaries_length J.x.C
  have hr : Ready I r s w m (copyC k) vals := by
    simp only [↓reduceIte,Nat.reduceEqDiff,Op.eval,Int.natAbs_natCast,true_and,and_true,Ready,copyC,vals,Instr.access,Instr.dest,Instr.value,Ram.set,h.directory.cPos,
      h.directory.cCount,h.saved.n,h.saved.a,h.saved.b]
    omega
  obtain ⟨out,t,run,ht,hv,hf⟩ := convert_run I r reg.short h.inputs.1.target (by omega)
    (b := J.positions+2*J.n) (c := J.x.a+J.x.b) (by omega) (by omega) (by omega) hr
    (fun i hi => after_fixed (by simp [copyC,Fixed];omega) _ _)
    (by simp [after,copyC,vals,Instr.dest,Ram.set]) (by simp [after,copyC,vals,Instr.dest,Ram.set])
    (by simp [after,copyC,vals,Instr.dest,Ram.set]) (by simp [after,copyC,vals,Instr.dest,Ram.set])
  exact ⟨out,t,run,by simp [copyC] at ht;omega,hv,hf⟩

end Job
end Word3.Rank.Deploy
