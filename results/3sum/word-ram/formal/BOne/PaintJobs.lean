import BOne.Distinct

/-! Two binary positions suffice. Keep the original row numbers and
mask source values instead of compacting the input. Only the first two
roles need a mask. The third is tested at readback. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace BOne.Single
open Word3
abbrev width (n : ℕ) := (n+2).log2+1
abbrev Tone := Bool × Bool
abbrev Job (n : ℕ) := (Fin (width n) × Fin (width n)) × Tone × Tone

def swatches : List Tone := [(false,false),(false,true),(true,false),(true,true)]
def jobs (n : ℕ) : List (Job n) :=
  ((List.finRange (width n)) ×ˢ List.finRange (width n)) ×ˢ (swatches ×ˢ swatches)

theorem jobs_total (n : ℕ) : (jobs n).length = (width n)^2 * 16 := by
  rw [jobs,List.length_product,List.length_product,List.length_product,
    List.length_finRange,pow_two]
  rfl

variable {n l κ w : ℕ}

theorem each_job (u : Job n) : u ∈ jobs n := by
  have h (c : Tone) : c ∈ swatches := by rcases c with ⟨_|_,_|_⟩ <;> simp [swatches]
  rcases u with ⟨⟨a,b⟩,c,d⟩
  exact List.mem_product.mpr ⟨List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,
    List.mem_product.mpr ⟨h c,h d⟩⟩

def tone (r : Fin (width n) × Fin (width n)) (i : Fin l) : Tone :=
  (i.val.testBit r.1.val,i.val.testBit r.2.val)

theorem bit_diff (hl : l ≤ n) {i j : Fin l} (h : i ≠ j) :
    ∃ t : Fin (width n), i.val.testBit t.val ≠ j.val.testBit t.val := by
  by_contra! h'
  apply h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < width n
  · exact h' ⟨r,hr⟩
  have e : n+2 < 2^r := (Nat.log2_lt (by omega : n+2 ≠ 0)).mp (by unfold width at hr;omega)
  rw [Nat.testBit_lt_two_pow (by omega : i.val < 2^r),
      Nat.testBit_lt_two_pow (by omega : j.val < 2^r)]

def usable (u : Job n) (k : Fin l) : Prop :=
  u.2.1 ≠ u.2.2 ∧ tone u.1 k ≠ u.2.1 ∧ tone u.1 k ≠ u.2.2

instance (u : Job n) (k : Fin l) : Decidable (usable u k) := by unfold usable;infer_instance

theorem separate (hl : l ≤ n) {i j k : Fin l} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ u : Job n, usable u k ∧ tone u.1 i = u.2.1 ∧ tone u.1 j = u.2.2 := by
  obtain ⟨a,ha⟩ := bit_diff hl ij
  by_cases h : i.val.testBit a.val = k.val.testBit a.val
  · obtain ⟨b,hb⟩ := bit_diff hl ik
    refine ⟨((a,b),tone (a,b) i,tone (a,b) j),⟨?_,?_,?_⟩,rfl,rfl⟩
    · exact fun e => ha (congrArg Prod.fst e)
    · exact fun e => hb (congrArg Prod.snd e.symm)
    · exact fun e => ha (h.trans (congrArg Prod.fst e))
  obtain ⟨b,hb⟩ := bit_diff hl jk
  refine ⟨((a,b),tone (a,b) i,tone (a,b) j),⟨?_,?_,?_⟩,rfl,rfl⟩
  · exact fun e => ha (congrArg Prod.fst e)
  · exact fun e => h (congrArg Prod.fst e.symm)
  · exact fun e => hb (congrArg Prod.snd e.symm)

variable (x : Single)
def mask (r : Fin (width n) × Fin (width n)) (c : Tone) (i : x.Pos) : ℤ :=
  4*x.val i + if tone r i = c then 0 else 1

def paint (u : Job n) : Instance :=
  ⟨x.len,x.len,x.len,x.mask u.1 u.2.1,x.mask u.1 u.2.2,fun k => -4*x.val k,x.f,x.g⟩

theorem masked (u : Job n) (i j k : x.Pos) :
    (x.paint u).A i + (x.paint u).B j = (x.paint u).C k ↔
      x.val i + x.val j + x.val k = 0 ∧ tone u.1 i = u.2.1 ∧ tone u.1 j = u.2.2 := by
  change x.mask _ _ i + x.mask _ _ j = -4*x.val k ↔ _
  unfold mask
  by_cases hz : x.val i + x.val j + x.val k = 0
  · by_cases h : tone u.1 i = u.2.1 <;> by_cases h' : tone u.1 j = u.2.2 <;>
      simp [h,h',hz] <;> omega
  · split_ifs with h h' <;> simp [hz] <;> omega

theorem admissible (hx : Admissible x.input n κ w) (u : Job n) :
    Admissible (x.paint u) (n+2) (κ+3) w := by
  have hl : x.len ≤ n := hx.lengthA
  have hN : 4*n^κ+1 ≤ (n+2)^(κ+3) := by
    have ha := Nat.pow_le_pow_left (Nat.le_add_right n 2) κ
    have hb := Nat.pow_le_pow_left (Nat.le_add_left 2 n) 3
    have hc : 0 < (n+2)^κ := Nat.pow_pos (by omega)
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul_left _ hb)
    omega
  have bound (i : x.Pos) : (x.val i).natAbs ≤ n^κ := hx.valuesA i
  have h (i : x.Pos) (r : Fin (width n) × Fin (width n)) (c : Tone) :
      (x.mask r c i).natAbs ≤ (n+2)^(κ+3) := by
    have := bound i
    unfold mask
    split <;> omega
  have h0 : x.len ≤ n+2 := by omega
  refine ⟨h0,h0,h0,fun i => h i _ _,fun i => h i _ _,?_,?_,?_⟩
  · intro i
    have := bound i
    change (-4*x.val i).natAbs ≤ _
    omega
  · exact fun i => (hx.weightsA i).trans (Nat.pow_le_pow_left (by omega) _)
  · exact fun i => (hx.weightsB i).trans (Nat.pow_le_pow_left (by omega) _)

end BOne.Single
