import Mathlib.Data.Nat.Choose.Bounds
import Word3.RankRam
import Word3.RankObserved

/-!
A charged gate for a computed candidate score. Its two input registers hold
the old and the trial score. The fixed constants depend only on p, k, and
the row phase. Register 4 is zero precisely on acceptance. The results below
bound all four words for the three classes of checks used in the selection.
-/

namespace Word3.Rank.GateRam
open Word3.Ram
variable {p d h l k n ell r s w q g a b : ℕ} [hp : Fact p.Prime] {A E M : Type} {m : Store}

def code (q g : ℕ) : Code :=
  .seq (.atom (.const 2 q))
  (.seq (.atom (.const 3 (↑(8*g) : ℤ)))
  (.seq (.atom (.bin 2 .mul 0 2))
  (.seq (.atom (.bin 3 .mul 1 3))
        (.atom (.bin 4 .lt 3 2)))))

def flag (a b q g : ℕ) : ℤ := if 8*g*b < a*q then 1 else 0

structure Width (w q g a b : ℕ) : Prop where
  denominator : q ≤ w
  numerator : 8*g ≤ w
  left : a*q ≤ w
  right : 8*g*b ≤ w

theorem code_size (q g : ℕ) : (code q g).size = q+8*g+62 := by
  simp [code,Code.size,Instr.size]
  omega

theorem flag_zero : flag a b q g = 0 ↔ a*q ≤ 8*g*b := by
  unfold flag
  split <;> omega

theorem execute (I : Store) (r : ℕ) (hs : 5 ≤ s) (hw : Width w q g a b)
    (ha : m 0 = a) (hb : m 1 = b) (h1 : 1 ≤ w) :
    ∃ out, Run I r s w (code q g) m out 84 ∧ out 4 = flag a b q g ∧
      ∀ i, i < 2 ∨ 5 ≤ i → out i = m i := by
  let m1 := set m 2 q
  let m2 := set m1 3 (↑(8*g) : ℤ)
  let m3 := set m2 2 (↑(a*q) : ℤ)
  let m4 := set m3 3 (↑(8*g*b) : ℤ)
  let m5 := set m4 4 (flag a b q g)
  have r1 : Run I r s w (.atom (.const 2 q)) m m1 16 :=
    DotRam.atom_value (i := .const 2 q) (z := ↑q) (by simp [Instr.access];omega)
      rfl (by rw [Int.natAbs_natCast]; exact hw.denominator)
  have r2 : Run I r s w (.atom (.const 3 (↑(8*g) : ℤ))) m1 m2 16 :=
    DotRam.atom_value (i := .const 3 (↑(8*g) : ℤ)) (z := ↑(8*g))
      (by simp [Instr.access];omega) rfl (by rw [Int.natAbs_natCast]; exact hw.numerator)
  have r3 : Run I r s w (.atom (.bin 2 .mul 0 2)) m2 m3 16 :=
    DotRam.atom_value (i := .bin 2 .mul 0 2) (z := ↑(a*q)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,m2,m1,Ram.set,ha])
      (by rw [Int.natAbs_natCast];exact hw.left)
  have r4 : Run I r s w (.atom (.bin 3 .mul 1 3)) m3 m4 16 :=
    DotRam.atom_value (i := .bin 3 .mul 1 3) (z := ↑(8*g*b)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,m3,m2,m1,Ram.set,hb]; ring)
      (by rw [Int.natAbs_natCast];exact hw.right)
  have r5 : Run I r s w (.atom (.bin 4 .lt 3 2)) m4 m5 16 := by
    refine DotRam.atom_value (i := .bin 4 .lt 3 2) (z := flag a b q g)
      (by simp [Instr.access];omega) ?_ ?_
    · have hl : m4 3 = (↑(8*g*b) : ℤ) := by simp [m4]
      have hr : m4 2 = (↑(a*q) : ℤ) := by simp [m4,m3,Ram.set]
      simp only [Instr.value, Op.eval, hl, hr, flag, Int.ofNat_lt]
    · unfold flag;split <;> simp [h1]
  refine ⟨m5,.seq r1 (.seq r2 (.seq r3 (.seq r4 r5))),set_same _ _ _,?_⟩
  intro i hi
  have h2 : i ≠ 2 := by omega
  have h3 : i ≠ 3 := by omega
  have h4 : i ≠ 4 := by omega
  simp [m5,m4,m3,m2,m1,Ram.set,h2,h3,h4]

def FitsTest (w : ℕ) (T : Test M) : Prop :=
  ∀ i, Width w T.denominator T.gain (T.value i) T.before

theorem run_test (I : Store) (r : ℕ) (hs : 5 ≤ s) (T : Test M) (i : M)
    (hw : FitsTest w T) (h1 : 1 ≤ w) (ha : m 0 = T.value i) (hb : m 1 = T.before) :
    ∃ out, Run I r s w (code T.denominator T.gain) m out 84 ∧
      (out 4 = 0 ↔ T.Pass i) ∧ ∀ j, j < 2 ∨ 5 ≤ j → out j = m j := by
  obtain ⟨out,hRun,hflag,hpres⟩ := execute I r hs (hw i) ha hb h1
  exact ⟨out,hRun,hflag ▸ flag_zero,hpres⟩


theorem Width.of_bounds {u v : ℕ} (hq : q ≤ u) (hg : 8*g ≤ u)
    (ha : a ≤ v) (hb : b ≤ v) (hv : 1 ≤ v) : Width (u*v) q g a b := by
  have hu := Nat.le_mul_of_pos_right u hv
  exact ⟨hq.trans hu,hg.trans hu,by rw [mul_comm]; exact Nat.mul_le_mul hq ha,
    Nat.mul_le_mul hg hb⟩

def factor (p k : ℕ) := p+p^k+p^(2*k)+8*p+8+1
def bound (n d k B : ℕ) := 1 + 2*n^2 + initialB n d k + initialC n d k + B
def limit (p n d k B : ℕ) := factor p k * bound n d k B

structure AllFit (w : ℕ) (R : Checks M) : Prop where
  first : FitsTest w R.first
  second : FitsTest w R.second
  third : FitsTest w R.third

theorem limit_pos (p n d k B : ℕ) : 1 ≤ limit p n d k B := by
  unfold limit factor bound
  exact Nat.mul_pos (by omega) (by omega)

omit hp in
theorem fits {B : ℕ} (T : Test M) (hq : T.denominator ≤ factor p k)
    (hg : 8 * T.gain ≤ factor p k) (hb : T.before ≤ bound n d k B)
    (hv : ∀ i, T.value i ≤ bound n d k B) : FitsTest (limit p n d k B) T :=
  fun i => Width.of_bounds hq hg (hv i) hb (by unfold bound;omega)

variable [DecidableEq A] {D : Data A p d} {B : ℕ}

theorem safe_collision (hd : D.Sizes n) (P : Plan p d h l) :
    D.collision P ≤ bound n d k B := by
  have := D.collision_bound P hd
  unfold bound
  omega

omit [DecidableEq A] in
theorem safe_bucket (hd : D.Sizes n) (P : Plan p d h l) :
    D.bucket P k ≤ bound n d k B := by
  have hh : D.bucket P k ≤ initialB n d k := D.bucket_bound P hd k
  unfold bound
  omega

omit [DecidableEq A] in
theorem safe_cert (hd : D.Sizes n) (P : Plan p d h l) :
    D.cert P k ≤ bound n d k B := by
  have hh : D.cert P k ≤ initialC n d k := D.cert_bound P hd k
  unfold bound
  omega

theorem safe_high (hd : D.Sizes n) (P : Plan p d h l) (k B : ℕ) :
    AllFit (limit p n d k B) (D.highChecks P k) := by
  constructor
  · apply fits _ _ _ (safe_collision hd P) (fun i => safe_collision hd (P.highStep (menu p d (2*k) i)))
    all_goals simp only [Data.highChecks,factor];omega
  · apply fits _ _ _ (safe_bucket hd P) (fun i => safe_bucket hd (P.highStep (menu p d (2*k) i)))
    all_goals simp only [Data.highChecks,factor];omega
  · apply fits _ _ _ (safe_cert hd P) (fun i => safe_cert hd (P.highStep (menu p d (2*k) i)))
    all_goals simp only [Data.highChecks,factor];omega

theorem safe_middle (hd : D.Sizes n) (P : Plan p d h l) (k B : ℕ) :
    AllFit (limit p n d k B) (D.middleChecks P k) := by
  constructor
  · apply fits _ _ _ (safe_collision hd P) (fun i => safe_collision hd (P.lowStep (menu p d (2*k) i)))
    all_goals simp only [Data.middleChecks,factor];omega
  · apply fits _ _ _ (safe_bucket hd P) (fun i => safe_bucket hd (P.lowStep (menu p d (2*k) i)))
    all_goals simp only [Data.middleChecks,factor];omega
  · apply fits _ _ _ (safe_cert hd P) (fun i => safe_cert hd (P.lowStep (menu p d (2*k) i)))
    all_goals simp only [Data.middleChecks,factor];omega

theorem safe_tail (hd : D.Sizes n) (P : Plan p d h l) (k : ℕ)
    {S : Returns E p d ell} (hb : S.total ≤ B) :
    AllFit (limit p n d k B) (D.tailChecks P S k) := by
  constructor
  · apply fits _ _ _ (safe_collision hd P) (fun i => safe_collision hd (P.lowStep (menu p d (2*k) i)))
    all_goals simp only [Data.tailChecks,factor];omega
  · apply fits
    · simp only [Data.tailChecks,factor];omega
    · simp only [Data.tailChecks,factor];omega
    · change S.total ≤ _
      unfold bound
      omega
    · intro i
      change (S.trial (menu p d (2*k) i)).total ≤ _
      have h' : (S.trial (menu p d (2*k) i)).total ≤ S.total :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      unfold bound
      omega
  · apply fits _ _ _ (safe_cert hd P) (fun i => safe_cert hd (P.lowStep (menu p d (2*k) i)))
    all_goals simp only [Data.tailChecks,factor];omega


def exponent (p k u v : ℕ) := Nat.clog 2 (factor p k) + (3 + (2*k+2+u*(2*k)+v))

omit hp in
theorem short {u v : ℕ} (p k : ℕ) (hd : d ≤ (n+2)^u) (hB : B ≤ (n+2)^v) :
    limit p n d k B ≤ (n+2)^(exponent p k u v) := by
  let N := n+2
  let r := 2*k+2+u*(2*k)+v
  have hN : 2 ≤ N := Nat.le_add_left _ _
  have hpos : 0 < N := by omega
  have hbase : n ≤ N := Nat.le_add_right _ _
  have hf : factor p k ≤ N^(Nat.clog 2 (factor p k)) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_left hN _)
  have ha : n^2 ≤ N^r :=
    (Nat.pow_le_pow_left hbase 2).trans (Nat.pow_le_pow_right hpos (by unfold r;omega))
  have hb : n^k * d.choose k ≤ N^r := by
    calc
      _ ≤ N^k * (N^u)^k := Nat.mul_le_mul (Nat.pow_le_pow_left hbase _)
        ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _))
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right hpos
        unfold r
        rw [Nat.mul_left_comm u 2 k]
        omega
  have hc : initialC n d k ≤ N^r := by
    calc
      _ ≤ N^(2*k+1) * (N^u)^(2*k) := Nat.mul_le_mul (Nat.pow_le_pow_left hbase _)
        ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _))
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right hpos (by unfold r;omega)
  have hv : B ≤ N^r := hB.trans (Nat.pow_le_pow_right hpos (by unfold r;omega))
  have hone : 0 < N^r := Nat.pow_pos hpos
  have hm : bound n d k B ≤ 8 * N^r := by
    unfold bound initialB
    rw [mul_assoc 3]
    omega
  have h8 : 8 ≤ N^3 := Nat.pow_le_pow_left hN 3
  unfold limit exponent
  rw [pow_add (n+2),pow_add (n+2) 3]
  exact Nat.mul_le_mul hf (hm.trans (Nat.mul_le_mul_right _ h8))

theorem current_width {S : Returns E p d ell} (hd : D.Sizes n)
    (P : Plan p d h l) (k : ℕ) (hS : S.total ≤ B) {u v : ℕ}
    (hdig : d ≤ (n+2)^u) (hB : B ≤ (n+2)^v) :
    limit p n d k B ≤ (n+2)^(exponent p k u v) ∧
    AllFit (limit p n d k B) (D.highChecks P k) ∧
    AllFit (limit p n d k B) (D.middleChecks P k) ∧
    AllFit (limit p n d k B) (D.tailChecks P S k) :=
  ⟨short _ _ hdig hB,safe_high hd P k B,safe_middle hd P k B,safe_tail hd P k hS⟩

end Word3.Rank.GateRam
