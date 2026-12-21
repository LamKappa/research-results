import Word3.ZeroRamTrial
import Word3.ZeroTerminal

/-!
A uniform shared-model RAM implementation of the decoder *after* the three moment
arrays have been computed. The program uses a fixed register window for each K.
No term of the input size, no array value and no support list occurs in the code.
The machine visits every tuple, so on valid inputs it returns the same answers
as the first-success implementation even when many tuples pass.
-/

namespace Word3.Zero.Low

open Word3.Ram

def units (base : ℕ) := base + 2
def counts (base K : ℕ) := units base + 2*K + 1
def weights (base K : ℕ) := counts base K + K + 1
def output (base K : ℕ) := weights base K + K + 1
def scratch (base K : ℕ) := counter (output base K) K
def regs (base K : ℕ) := (List.range K).map (counter (output base K))

def testTree (base K : ℕ) :=
  rootsExp false (units base) (regs base K ++ regs base K) 0
def leftTree (base K : ℕ) := channelExp (counts base K) (regs base K)
def rightTree (base K : ℕ) := channelExp (weights base K) (regs base K)
def required (base K : ℕ) := scratch base K +
  trialDepth (testTree base K) (leftTree base K) (rightTree base K)
def trialCode (base K : ℕ) := trial (scratch base K) (output base K)
  (testTree base K) (leftTree base K) (rightTree base K)
def price (base K : ℕ) := trialPrice (testTree base K) (leftTree base K) (rightTree base K)

def decode (base K : ℕ) : Code :=
  .seq (.atom (.const (base+1) 1))
    (enumerate base (output base K) (trialCode base K) 0 K)

structure Ready (base B K : ℕ) (m : Store) (u v w : ℕ → ℤ) : Prop where
  bound : m base = (B : ℤ)
  unit : ∀ l ≤ 2*K, m (units base+l) = u l
  count : ∀ l ≤ K, m (counts base K+l) = v l
  weight : ∀ l ≤ K, m (weights base K+l) = w l

def digitsOf (base K : ℕ) (m : Store) :=
  (List.range K).map fun i => (m (counter (output base K) i)).toNat

variable {base B K P r s L : ℕ} {I m : Store} {u v w : ℕ → ℤ}
    {C : Context base (output base K)}

theorem digitsOf_length (base K : ℕ) (m : Store) : (digitsOf base K m).length = K := by
  simp [digitsOf]

theorem digitsOf_holds (hv : C.Valid K m) :
    Holds (scratch base K) C.B m (regs base K) (digitsOf base K m) := by
  apply List.forall₂_iff_get.mpr
  constructor
  · simp [regs, digitsOf]
  · intro i hi hi'
    have hik : i < K := by simpa [regs] using hi
    obtain ⟨a, ha, he⟩ := hv i hik
    simp only [List.get_eq_getElem, regs, digitsOf, List.getElem_map, List.getElem_range,
      he, Int.toNat_natCast]
    exact ⟨by unfold scratch counter; omega, ha, trivial⟩

theorem digitsOf_eq {ts : List ℕ} (hl : ts.length = K)
    (ht : ∀ i, C.target i = ts.getD i 0) (hm : C.Hit K m) : digitsOf base K m = ts := by
  apply List.ext_getElem ((digitsOf_length _ _ _).trans hl.symm)
  intro i _ hi
  have he := hm i (by omega)
  simp only [digitsOf, List.getElem_map, List.getElem_range, he, Int.toNat_natCast, ht,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem trial_trees
    (hready : Ready base C.B K C.init u v w)
    (hf : C.Fixed m) (hv : C.Valid K m)
    (hp : 1 ≤ P) (hu : ∀ j ≤ 2*K, (u j).natAbs ≤ P)
    (hc : ∀ j ≤ K, (v j).natAbs ≤ P) (hw : ∀ j ≤ K, (w j).natAbs ≤ P)
    (hL : P*(C.B+1)^(2*K) ≤ L) :
    let xs := digitsOf base K m
    Expr.Safe (scratch base K) L m (testTree base K) ∧
    Expr.Safe (scratch base K) L m (leftTree base K) ∧
    Expr.Safe (scratch base K) L m (rightTree base K) ∧
    ((testTree base K).value m = 0 ↔ passes u xs = true) ∧
    (leftTree base K).value m = readChannel xs v ∧
    (rightTree base K).value m = readChannel xs w := by
  have hh := digitsOf_holds hv
  have hlen := digitsOf_length base K m
  have htop : output base K ≤ scratch base K := by unfold scratch counter; omega
  have hL' := (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (n := C.B+1)
    (by omega) (show K ≤ 2*K by omega))).trans hL
  have uBlock : ∀ j ≤ 2*K, units base+j < scratch base K ∧
      m (units base+j) = u j ∧ (u j).natAbs ≤ P := by
    intro j hj
    have h : units base+j < output base K := by unfold output weights counts; omega
    exact ⟨by omega, (hf _ h).trans (hready.unit _ hj), hu _ hj⟩
  have vBlock : ∀ j ≤ K, counts base K+j < scratch base K ∧
      m (counts base K+j) = v j ∧ (v j).natAbs ≤ P := by
    intro j hj
    have h : counts base K+j < output base K := by unfold output weights; omega
    exact ⟨by omega, (hf _ h).trans (hready.count _ hj), hc _ hj⟩
  have wBlock : ∀ j ≤ K, weights base K+j < scratch base K ∧
      m (weights base K+j) = w j ∧ (w j).natAbs ≤ P := by
    intro j hj
    have h : weights base K+j < output base K := by unfold output; omega
    exact ⟨by omega, (hf _ h).trans (hready.weight _ hj), hw _ hj⟩
  obtain ⟨ht, he, _⟩ := rootsExp_spec false (hh.append hh) hp uBlock
    (j := 0) (by rw [List.length_append]; omega) hL
  obtain ⟨hv', hev⟩ := channelExp_spec hh hp vBlock hlen.le hL'
  obtain ⟨hw', hew⟩ := channelExp_spec hh hp wBlock hlen.le hL'
  refine ⟨ht, hv', hw', ?_, hev, hew⟩
  simp only [testTree, he, active, Bool.false_eq_true, ↓reduceIte, passes, beq_iff_eq]

theorem decoderStage {ts : List ℕ}
    (hready : Ready base C.B K C.init u v w) (hs : required base K ≤ s)
    (hp : 1 ≤ P) (hu : ∀ j ≤ 2*K, (u j).natAbs ≤ P)
    (hc : ∀ j ≤ K, (v j).natAbs ≤ P) (hw : ∀ j ≤ K, (w j).natAbs ≤ P)
    (hL : P*(C.B+1)^(2*K) ≤ L)
    (hl : ts.length = K) (ht : ∀ i, C.target i = ts.getD i 0)
    (hpass : passes u ts = true)
    (hok : ∀ xs : List ℕ, xs.length = K → passes u xs = true →
      readChannel xs v = C.left ∧ readChannel xs w = C.right) :
    C.Stage I r s L K (trialCode base K) (price base K) := by
  apply trial_stage (hp := rfl) hs
  intro m hf hv
  obtain ⟨htest, hleft, hright, heq, hval, hval'⟩ := trial_trees hready hf hv hp hu hc hw hL
  refine ⟨htest, hleft, hright, ?_, ?_⟩
  · intro hz
    rw [hval, hval']
    exact hok _ (digitsOf_length _ _ _) (heq.mp hz)
  · intro hhit
    apply heq.mpr
    rwa [digitsOf_eq hl ht hhit]

theorem decode_run {ts : List ℕ} {a b : ℤ}
    (hready : Ready base B K m u v w) (hs : required base K ≤ s)
    (hp : 1 ≤ P) (hu : ∀ j ≤ 2*K, (u j).natAbs ≤ P)
    (hc : ∀ j ≤ K, (v j).natAbs ≤ P) (hw : ∀ j ≤ K, (w j).natAbs ≤ P)
    (hB : B ≤ L) (hL : P*(B+1)^(2*K) ≤ L)
    (hts : ts ∈ tuples B K) (hpass : passes u ts = true)
    (hok : ∀ xs : List ℕ, xs.length = K → passes u xs = true →
      readChannel xs v = a ∧ readChannel xs w = b) :
    ∃ n t, Run I r s L (decode base K) m n t ∧
      t ≤ (B+1)^K * (price base K + 21*K) + 17 ∧
      n (output base K) = a ∧ n (output base K+1) = b ∧
      ∀ i < output base K, i ≠ base+1 → n i = m i := by
  have hlow : base+1 < output base K := by unfold output weights counts units; omega
  have htop : output base K ≤ scratch base K := by unfold scratch counter; omega
  have hcap : scratch base K ≤ s := (Nat.le_add_right _ _).trans hs
  have h1 : 1 ≤ L := Nat.le_trans (Nat.mul_pos hp
    (Nat.one_le_pow (2*K) (B+1) (by omega))) hL
  let init := set m (base+1) 1
  have hstart : Run I r s L (.atom (.const (base+1) 1)) m init 16 :=
    .atom (by change base+1 < s; omega) h1
  obtain ⟨hl, hb⟩ := mem_tuples.mp hts
  have hall : ∀ i, ts.getD i 0 ≤ B := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i < ts.length
    · rw [List.getElem?_eq_getElem hi]
      exact hb _ (List.getElem_mem hi)
    · simp [List.getElem?_eq_none (by omega : ts.length ≤ i)]
  have hready' : Ready base B K init u v w := by
    refine ⟨(set_ne _ _ (by omega : base ≠ base+1)).trans hready.bound, ?_, ?_, ?_⟩
    · intro l h
      exact (set_ne _ _ (by unfold units; omega)).trans (hready.unit l h)
    · intro l h
      exact (set_ne _ _ (by unfold counts units; omega)).trans (hready.count l h)
    · intro l h
      exact (set_ne _ _ (by unfold weights counts units; omega)).trans (hready.weight l h)
  let c : Context base (output base K) := ⟨B, init, (fun i => ts.getD i 0),
    a, b, hlow, hready'.bound, set_same _ _ _, hall⟩
  have hstage := decoderStage (I := I) (r := r) (C := c) hready' hs hp hu hc hw hL
    hl (fun _ => rfl) hpass hok
  have hstep := Context.enumerateStage (k := 0) (d := K) (C := c)
    (inner := trialCode base K) (price := price base K) (I := I) (r := r)
    (s := s) (w := L) (by simpa using hstage) (by simpa [scratch] using hcap) hB
  obtain ⟨n, t, hr, ht, hf, _, hg⟩ := hstep init (fun _ _ => rfl) (by intro i hi; omega)
  obtain ⟨ha, hb'⟩ := hg (.inr (by intro i hi; omega))
  refine ⟨n, _, .seq hstart hr, ?_, ha, hb', ?_⟩
  · change t ≤ (B+1)^K * (price base K + 21*K) at ht
    omega
  · exact fun i hi hne => (hf i hi).trans (set_ne _ _ hne)

end Word3.Zero.Low
