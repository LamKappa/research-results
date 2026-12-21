import Word3.RankSearchCode

/-! An actual parameter-search instruction tree. Only d is input data;
p, K, the code, scratch span and polynomial exponent are fixed beforehand. -/

namespace Word3.Rank.FieldRam
open Scalar Packed Word3.Ram
variable {p K d r s w : ℕ} [hp : Fact p.Prime] {m : Store}

def scale (p K d : ℕ) := p * fieldSizeTarget p d K

theorem scale_two (K d : ℕ) : 2 ≤ scale p K d :=
  (show 2 ≤ fieldSizeTarget p d K from target_gt_one p d K).trans (Nat.le_mul_of_pos_left _ hp.out.pos)

theorem dimension_le (K d : ℕ) : d ≤ scale p K d := by
  apply le_trans _ (Nat.le_mul_of_pos_left (fieldSizeTarget p d K) hp.out.pos)
  exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp.out.pos)).trans (le_max_right _ _)

omit hp in
theorem scale_linear (p K d : ℕ) : scale p K d ≤ (2*p+p^(2*K+1))*(d+1) := by
  unfold scale fieldSizeTarget
  apply le_trans (Nat.mul_le_mul_left _ (show max 2 (p^(2*K)*d) ≤ 2+p^(2*K)*d by omega))
  rw [Nat.mul_add,Nat.mul_comm p 2,← Nat.mul_assoc,← pow_succ' p (2*K)]
  rw [Nat.add_mul,Nat.mul_add (2*p),Nat.mul_add (p^(2*K+1))]
  omega

def context (p K : ℕ) [Fact p.Prime] : Context ℕ where
  size := scale p K
  two := scale_two K
  lo := 1
  ready x m := m 0 = x
  move := fun h he => (he 0 (by decide)).trans h

def dimension (p K : ℕ) [Fact p.Prime] : Calc (context p K) id :=
  Calc.reg _ 0 1 (by change (0:ℕ) < 1; decide) (fun _ _ h => h) (fun d => by
    rw [pow_one];exact dimension_le K d)

def field (p K : ℕ) [Fact p.Prime] : Degree (context p K) p :=
  setup p K (dimension p K) (fun _ => le_rfl)

def builder (p K : ℕ) [Fact p.Prime] :
    Compiled (context p K) (fun d => search p (extensionDegree p d K)) 1 :=
  (field p K).searchCode.build 1 le_rfl

theorem run_search (p K d : ℕ) [Fact p.Prime] (I : Store) (r : ℕ)
    (hs : 1 + (builder p K).span ≤ s) (hw : (scale p K d)^(builder p K).exp ≤ w)
    (hm : m 0 = d) :
    ∃ out ticks b, Run I r s w (builder p K).code m out ticks ∧
      ticks ≤ (scale p K d)^(builder p K).exp ∧ out 0 = d ∧ out 1 = (b : ℕ) ∧
      b < p^(extensionDegree p d K) ∧
      modulusSearch p (extensionDegree p d K) = some (unpack p (extensionDegree p d K) b) ∧
      Irreducible (modulus (unpack p (extensionDegree p d K) b)) := by
  obtain ⟨out,t,hr,ht,hpres,he⟩ := (builder p K).run d m I r s w hm hs hw
  exact ⟨out,t,_,hr,ht,(hpres 0 (by decide)).trans hm,he,
    search_spec p (degree_pos p d K)⟩

end Word3.Rank.FieldRam
