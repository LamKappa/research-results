import Word3.RankPartitionRam

/-! Gather the new residues by representative position in the original
row-major projection matrix. Repeated input positions need not be contiguous. -/

namespace Word3.Rank.Partition
open Word3.Ram DotRam

def gatherOne : Code :=
  Raw.next (.load 1 2) <|
  Raw.next (.bin 1 .add 14 1) <|
  Raw.next (.load 1 1) <|
  Raw.next (.store 3 1) <|
  Raw.next (.bin 2 .add 2 15) <|
  Raw.next (.bin 3 .add 3 15) <|
  .atom (.bin 4 .sub 4 15)

structure GatherState (m : Store) (a b n base : ℕ) : Prop where
  pos : m 2 = a
  dest : m 3 = b
  left : m 4 = n
  matrix : m 14 = base
  one : m 15 = 1

def guard (m u : Store) (b n : ℕ) := ∀ j, (j=0 ∨ 5≤j) →
  (j<b ∨ b+n≤j) → u j = m j

variable {A : Type} {s w a b n base j y : ℕ} {m : Store}

theorem gather_one (I : Store) (r : ℕ) (hs : s ≤ w)
    (ha : 22 ≤ a) (hab : a < b) (hb : b < s) (hn : n ≤ w)
    (hp : m a = ↑j) (hv : m (base+j) = ↑y) (hy : y ≤ w)
    (hl : 22 ≤ base+j) (hu : base+j < b) (h : GatherState m a b (n+1) base) :
    ∃ out, Run I r s w gatherOne m out 118 ∧ GatherState out (a+1) (b+1) n base ∧
      out b = y ∧ guard m out b 1 := by
  let v₁ := set m 1 j
  let v₂ := set v₁ 1 (↑(base+j) : ℤ)
  let v₃ := set v₂ 1 y
  let v₄ := set v₃ b y
  let v₅ := set v₄ 2 (↑(a+1) : ℤ)
  let v₆ := set v₅ 3 (↑(b+1) : ℤ)
  let v₇ := set v₆ 4 n
  have r₁ : Run I r s w (.atom (.load 1 2)) m v₁ 16 :=
    atom_value (i := .load 1 2) (z := ↑j) (by simp [Instr.access,h.pos];omega)
      (by simp [Instr.value,h.pos,hp]) (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 1 .add 14 1)) v₁ v₂ 16 :=
    atom_value (i := .bin 1 .add 14 1) (z := ↑(base+j))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,v₁,Ram.set,h.matrix]) (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.load 1 1)) v₂ v₃ 16 :=
    atom_value (i := .load 1 1) (z := ↑y)
      (by simp [Instr.access,v₂];omega)
      (by rw [Instr.value,show v₂ 1 = ↑(base+j) by exact set_same _ _ _,Int.toNat_natCast]
          exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans hv))
      (by rw [Int.natAbs_natCast];omega)
  have h3 : v₃ 3 = b := by simp [v₃,v₂,v₁,Ram.set,h.dest]
  have r₄ : Run I r s w (.atom (.store 3 1)) v₃ v₄ 16 := by
    have rr := atom_value (I := I) (r := r) (s := s) (w := w) (m := v₃)
      (i := .store 3 1) (z := ↑y) (by simp [Instr.access,h3];omega)
      (by simp [Instr.value,v₃]) (by rw [Int.natAbs_natCast];omega)
    simpa only [Instr.dest,h3,Int.toNat_natCast] using rr
  have low (t) (ht : 2 ≤ t) (ht' : t≤15) : v₄ t = m t :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))))
  have r₅ : Run I r s w (.atom (.bin 2 .add 2 15)) v₄ v₅ 16 :=
    atom_value (i := .bin 2 .add 2 15) (z := ↑(a+1))
      (by simp [Instr.access];omega)
      (by rw [Instr.value,low 2 (by decide) (by decide),low 15 (by decide) (by decide),
        h.pos,h.one,Op.eval];omega) (by rw [Int.natAbs_natCast];omega)
  have r₆ : Run I r s w (.atom (.bin 3 .add 3 15)) v₅ v₆ 16 :=
    atom_value (i := .bin 3 .add 3 15) (z := ↑(b+1))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,v₅,Ram.set,low 3 (by decide) (by decide),
        low 15 (by decide) (by decide),h.dest,h.one])
      (by rw [Int.natAbs_natCast];omega)
  have r₇ : Run I r s w (.atom (.bin 4 .sub 4 15)) v₆ v₇ 16 :=
    atom_value (i := .bin 4 .sub 4 15) (z := ↑n)
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,v₆,v₅,Ram.set,low 4 (by decide) (by decide),
        low 15 (by decide) (by decide),h.left,h.one])
      (by rw [Int.natAbs_natCast];omega)
  have late (t) (ht : t=0 ∨ 5 ≤ t) : v₇ t = v₄ t :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))
  refine ⟨v₇,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ (.seq r₆ r₇))))),?_,
    (late b (by omega)).trans (set_same _ _ _),?_⟩
  · exact ⟨(set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans (set_same _ _ _)),
      (set_ne _ _ (by decide)).trans (set_same _ _ _),set_same _ _ _,
      (late 14 (by decide)).trans ((low _ (by decide) (by decide)).trans h.matrix),
      (late 15 (by decide)).trans ((low _ (by decide) (by decide)).trans h.one)⟩
  intro t ht hout
  exact (late _ ht).trans ((set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))))

theorem gather_run (I : Store) (r : ℕ) (hs : s ≤ w)
    {xs : List A} {pos residue : A → ℕ}
    (ha : 22 ≤ a) (hab : a+xs.length ≤ b) (hb : b+xs.length ≤ s)
    (hpos : data m a xs pos)
    (hres : ∀ i ∈ xs, m (base+pos i) = ↑(residue i))
    (hy : ∀ i ∈ xs, residue i ≤ w)
    (hl : ∀ i ∈ xs, 22 ≤ base+pos i) (hu : ∀ i ∈ xs, base+pos i < b)
    (h : GatherState m a b xs.length base) :
    ∃ out, Run I r s w (.loop 4 gatherOne) m out (xs.length*122+3) ∧
      GatherState out (a+xs.length) (b+xs.length) 0 base ∧
      data out b xs residue ∧ guard m out b xs.length := by
  induction xs generalizing m a b with
  | nil => exact ⟨m,.stop (by omega) (by simpa using h.left),h,fun i => i.elim0,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at hab hb h ⊢
    obtain ⟨hx,hp⟩ := data_cons.mp hpos
    have h₀ := List.mem_cons_self (a := x) (l := xs)
    obtain ⟨u,rr,reg,val,g⟩ := gather_one I r hs ha (by omega) (by omega) (by omega)
      hx (hres x h₀) (hy x h₀) (hl x h₀) (hu x h₀) h
    have hp' := data_move (u := u) hp fun j hj hj' => g j (by omega) (by omega)
    have tail (i) (hi : i ∈ xs) := List.mem_cons_of_mem x hi
    have read (i) (hi : i ∈ xs) : u (base+pos i) = ↑(residue i) := by
      have low := hl i (tail i hi)
      have high := hu i (tail i hi)
      exact (g _ (by omega) (by omega)).trans (hres i (tail i hi))
    obtain ⟨out,run,reg',vals,g'⟩ :=
      ih (by omega) (by omega) (by omega) hp' read (fun i hi => hy i (tail i hi))
        (fun i hi => hl i (tail i hi)) (fun i hi => (hu i (tail i hi)).trans (Nat.lt_succ_self _)) reg
    refine ⟨out,?_,?_,?_,?_⟩
    · rw [show (xs.length+1)*122+3 = 118+(xs.length*122+3)+4 by omega]
      exact .next (by omega) (by rw [h.left];omega) rr run
    · rw [show a+(xs.length+1) = a+1+xs.length by omega,show b+(xs.length+1) = b+1+xs.length by omega]
      exact reg'
    · exact data_cons.mpr ⟨(g' b (by omega) (by omega)).trans val,vals⟩
    intro t ht h
    exact (g' _ ht (by omega)).trans (g _ ht (by omega))

end Word3.Rank.Partition
