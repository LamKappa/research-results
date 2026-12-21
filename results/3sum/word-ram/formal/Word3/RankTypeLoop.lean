import Word3.RankReadType

/-! The representative-to-source map is an array of true position offsets.
The type loop gathers rows of the original digit matrix, one short stored
word per needed coordinate, and writes one packed projection per key. -/

namespace Word3.Rank.BinData
open Word3.Ram DotRam Raw Packed Partition
variable {A : Type} {p d k s w a b n base j : ℕ} [hp : Fact p.Prime] {m : Store}

structure Fields (m : Store) (p d base a b n : ℕ) : Prop where
  width : m 45 = d
  one : m 48 = 1
  matrix : m 49 = base
  prime : m 53 = p
  source : m 54 = a
  dest : m 55 = b
  left : m 56 = n

def sample (k : ℕ) : Code :=
  Raw.next (.load 57 54) <|
  Raw.next (.bin 57 .mul 57 45) <|
  Raw.next (.bin 57 .add 57 49) <|
  Raw.next (.const 58 0) <|
  .seq (projectCode 60 k) <|
  Raw.next (.store 55 58) <|
  Raw.next (.bin 54 .add 54 48) <|
  Raw.next (.bin 55 .add 55 48) <|
  .atom (.bin 56 .sub 56 48)

def unchanged (m u : Store) (b n : ℕ) :=
  ∀ l, (l < 54 ∨ 60 ≤ l) → (l < b ∨ b+n ≤ l) → u l = m l

theorem sample_run (I : Store) (r : ℕ) (hs : s ≤ w) (hd : 0 < d)
    (x : Dig p d) (z : Fin k → Fin d) (ha : 60+k ≤ a) (ha' : a < b)
    (hb : b < s) (hn : n ≤ w) (hbase : 60+k ≤ base)
    (hpos : m a = j) (hrow : base + j*d + d ≤ b)
    (hval : Block m (base+j*d) x) (hcoords : Coordinates m 60 z) (hpow : p^k ≤ w)
    (regs : Fields m p d base a b (n+1)) :
    ∃ out, Run I r s w (sample k) m out (k*68+137) ∧
      Fields out p d base (a+1) (b+1) n ∧
      out b = ↑(pack (x ∘ z)) ∧ unchanged m out b 1 := by
  let m₁ := set m 57 j
  let m₂ := set m₁ 57 (↑(j*d) : ℤ)
  let m₃ := set m₂ 57 (↑(base+j*d) : ℤ)
  let m₄ := set m₃ 58 0
  have hj := Nat.le_mul_of_pos_right j hd
  have r₁ : Run I r s w (.atom (.load 57 54)) m m₁ 16 :=
    atom_value (i := .load 57 54) (z := ↑j) (by simp [Instr.access,regs.source];omega)
      (by rw [Instr.value,regs.source,Int.toNat_natCast,hpos])
      (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 57 .mul 57 45)) m₁ m₂ 16 :=
    atom_value (i := .bin 57 .mul 57 45) (z := ↑(j*d))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,m₁,Ram.set,regs.width]) (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.bin 57 .add 57 49)) m₂ m₃ 16 :=
    atom_value (i := .bin 57 .add 57 49) (z := ↑(base+j*d))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,m₂,m₁,Ram.set,regs.matrix,add_comm])
      (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.const 58 0)) m₃ m₄ 16 :=
    atom_value (i := .const 58 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have early (l) (hl : l < 57 ∨ 60 ≤ l) : m₄ l = m l :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))))
  have mptr : m₄ 57 = ↑(base+j*d) := (set_ne _ _ (by decide)).trans (set_same _ _ _)
  obtain ⟨u,ru,hu,keep⟩ := project_code (a := base+j*d) (t := 60) (c := 0) I r hs z x
    (by omega) (by omega) le_rfl (by omega) mptr ((early _ (by decide)).trans regs.prime)
    (set_same _ _ _) (by simpa using hpow) (fun i => (early _ (by omega)).trans (hcoords i))
    (fun i => (early _ (by omega)).trans (hval i))
  rw [Nat.zero_mul,Nat.zero_add] at hu
  have stable (l) (hl : l < 57 ∨ 60 ≤ l) : u l = m l :=
    (keep _ (by omega) (by omega)).trans (early _ hl)
  have h55 := (stable 55 (by decide)).trans regs.dest
  let v₁ := set u b (pack (x ∘ z))
  let v₂ := set v₁ 54 (↑(a+1) : ℤ)
  let v₃ := set v₂ 55 (↑(b+1) : ℤ)
  let v₄ := set v₃ 56 n
  have r₅ : Run I r s w (.atom (.store 55 58)) u v₁ 16 := by
    have hr := atom_value (m := u) (I := I) (r := r) (s := s) (w := w)
      (i := .store 55 58) (z := ↑(pack (x ∘ z)))
      (by simp [Instr.access,h55];omega) hu
      (by rw [Int.natAbs_natCast];exact (pack_lt _).le.trans hpow)
    simpa only [Instr.dest,h55,Int.toNat_natCast] using hr
  have low (l) (hl : l < 57) : v₁ l = m l := (set_ne _ _ (by omega)).trans (stable _ (by omega))
  have r₆ : Run I r s w (.atom (.bin 54 .add 54 48)) v₁ v₂ 16 :=
    atom_value (i := .bin 54 .add 54 48) (z := ↑(a+1))
      (by simp [Instr.access];omega)
      (by rw [Instr.value,low 54 (by decide),low 48 (by decide),regs.source,regs.one,Op.eval];omega)
      (by rw [Int.natAbs_natCast];omega)
  have r₇ : Run I r s w (.atom (.bin 55 .add 55 48)) v₂ v₃ 16 :=
    atom_value (i := .bin 55 .add 55 48) (z := ↑(b+1))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,v₂,Ram.set,low 55 (by decide),low 48 (by decide),regs.dest,regs.one])
      (by rw [Int.natAbs_natCast];omega)
  have r₈ : Run I r s w (.atom (.bin 56 .sub 56 48)) v₃ v₄ 16 :=
    atom_value (i := .bin 56 .sub 56 48) (z := ↑n)
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,v₃,v₂,Ram.set,low 56 (by decide),low 48 (by decide),regs.left,regs.one])
      (by rw [Int.natAbs_natCast];omega)
  have late (l) (hl : l < 54 ∨ 60 ≤ l) : v₄ l = v₁ l :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))
  have same (l) (hl : l < 54) : v₄ l = m l := (late _ (by omega)).trans (low _ (by omega))
  have run := Run.seq r₁ <| Run.seq r₂ <| Run.seq r₃ <| Run.seq r₄ <|
    Run.seq ru (Run.seq r₅ (Run.seq r₆ (Run.seq r₇ r₈)))
  refine ⟨v₄,?_,?_,(late _ (by omega)).trans (set_same _ _ _),?_⟩
  · rw [show k*68+137 =
        16+(16+(16+(16+(k*68+1+(16+(16+(16+16+1)+1)+1)+1)+1)+1)+1)+1 by omega]
    exact run
  · exact ⟨(same _ (by decide)).trans regs.width,(same _ (by decide)).trans regs.one,
      (same _ (by decide)).trans regs.matrix,(same _ (by decide)).trans regs.prime,
      (set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans (set_same _ _ _)),
      (set_ne _ _ (by decide)).trans (set_same _ _ _),set_same _ _ _⟩
  intro l hl h
  exact (late _ hl).trans ((set_ne _ _ (by omega)).trans (stable _ (by omega)))


theorem type_loop (I : Store) (r : ℕ) (hs : s ≤ w) (hd : 0 < d)
    {xs : List A} {pos : A → ℕ} (x : A → Dig p d) (z : Fin k → Fin d)
    (ha : 60+k ≤ a) (ha' : a+xs.length ≤ b)
    (hb : b+xs.length ≤ s) (hbase : 60+k ≤ base)
    (hpos : data m a xs pos) (hrow : ∀ i ∈ xs, base + pos i*d + d ≤ b)
    (hval : ∀ i ∈ xs, Block m (base+pos i*d) (x i)) (hcoords : Coordinates m 60 z)
    (hpow : p^k ≤ w) (regs : Fields m p d base a b xs.length) :
    ∃ out, Run I r s w (.loop 56 (sample k)) m out (xs.length*(k*68+141)+3) ∧
      data out b xs (fun i => pack (x i ∘ z)) ∧ unchanged m out b xs.length := by
  induction xs generalizing m a b with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact ⟨m,.stop (by omega) (by simpa using regs.left),fun i => i.elim0,fun _ _ _ => rfl⟩
  | cons i xs ih =>
    simp only [List.length_cons] at ha' hb regs ⊢
    obtain ⟨hi,hrest⟩ := data_cons.mp hpos
    have hmem : i ∈ i::xs := List.mem_cons_self
    obtain ⟨u,rr,hreg,hout,hf⟩ :=
      sample_run I r hs hd (x i) z ha (by omega) (by omega) (by omega) hbase hi
        (hrow i hmem) (hval i hmem) hcoords hpow regs
    have hpos' := data_move (u := u) hrest (fun _ hl hu => hf _ (by omega) (by omega))
    have tail (j) (hj : j ∈ xs) := List.mem_cons_of_mem i hj
    have hrow' (j) (hj : j ∈ xs) := (hrow j (tail j hj)).trans (Nat.le_succ _)
    have hval' (j) (hj : j ∈ xs) : Block u (base+pos j*d) (x j) := by
      intro h
      have bound := hrow j (tail j hj)
      exact (hf _ (by omega) (by omega)).trans (hval j (tail j hj) h)
    have hcoord' : Coordinates u 60 z := fun t =>
      (hf _ (by omega) (by omega)).trans (hcoords t)
    obtain ⟨out,run,vals,hg⟩ := ih (by omega) (by omega) (by omega) hpos' hrow' hval' hcoord' hreg
    refine ⟨out,?_,data_cons.mpr ⟨(hg _ (by omega) (by omega)).trans hout,vals⟩,?_⟩
    · rw [Nat.succ_mul,show xs.length*(k*68+141)+(k*68+141)+3 =
        k*68+137+(xs.length*(k*68+141)+3)+4 by omega]
      exact .next (by omega) (by rw [regs.left];omega) rr run
    intro l hl he
    exact (hg _ hl (by omega)).trans (hf _ hl (by omega))

end Word3.Rank.BinData
