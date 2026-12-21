import Word3.RankScanFit

/-!
Tail accounting in the machine scan. The exact C evaluator may be
expensive in proportion to the number of returns. Its contribution is
bounded even when the third comparison rejects. Costs of the supplied
evaluator programs remain explicit hypotheses.
-/

namespace Word3.Rank.ScanRam
open Finset Word3.Ram
variable {A E : Type} [DecidableEq A] {p d h l k n ell s w r B : ℕ} [Fact p.Prime]
variable {D : Data A p d} {S : Returns E p d ell} {P : Plan p d h l}
variable {T : Stages} {U : Payload} {I m : Store}

abbrev tailContext (D : Data A p d) (P : Plan p d h l) (S : Returns E p d ell)
    (k : ℕ) (U : Payload) := menuContext p d (2*k) (D.tailChecks P S k) U

structure Prices (D : Data A p d) (P : Plan p d h l) (S : Returns E p d ell)
    (k : ℕ) (U : Payload) (T : Stages) (Y Ystar x y z unit : ℕ) : Prop where
  a : ∀ j < FieldRam.height p d (2*k), T.a.price j ≤ x
  screen : ∀ j < FieldRam.height p d (2*k),
    let C := tailContext D P S k U
    C.checks.first.Pass (C.row j) → T.b.price j ≤ y
  c : ∀ j < FieldRam.height p d (2*k),
    let C := tailContext D P S k U
    C.checks.Reached (C.row j) → T.c.price j ≤ z +
      unit * (S.trial (menu p d (2*k) (C.row j))).count (chosenLevel ell (Y*p) Ystar)

variable {Y Ystar x y z unit budget : ℕ}

theorem tail_payable (hv : S.Valid) (ht : S.total * Y ≤ budget)
    (costs : Prices D P S k U T Y Ystar x y z unit)
    (j : ℕ) (hj : j < FieldRam.height p d (2*k)) :
    payable (tailContext D P S k U) T j * Ystar ≤
      (x+406+y+z)*Ystar + unit*(8*budget) := by
  let C := tailContext D P S k U
  let i := C.row j
  let last := if C.checks.first.Pass i ∧ C.checks.second.Pass i then T.c.price j else 0
  have ha := costs.a j hj
  have hb : (if C.checks.first.Pass i then T.b.price j else 0) ≤ y := by
    split
    · exact costs.screen j hj (by assumption)
    · exact Nat.zero_le _
  have hc : last * Ystar ≤ z*Ystar + unit*(8*budget) := by
    unfold last
    split
    · rename_i ok
      apply le_trans (Nat.mul_le_mul_right _ (costs.c j hj ok))
      rw [add_mul,mul_assoc unit]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (D.screened_work P hv i Y Ystar budget ht ok.2)) _
    · simp
  have hprev := Nat.add_le_add (Nat.add_le_add_right ha 406) hb
  unfold payable
  rw [add_mul]
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ hprev) hc)
  exact le_of_eq (by ring)

theorem tail_whole (hv : S.Valid) (ht : S.total * Y ≤ budget)
    (costs : Prices D P S k U T Y Ystar x y z unit) :
    whole (tailContext D P S k U) T * Ystar ≤
      FieldRam.height p d (2*k) * ((x+406+y+z)*Ystar + unit*(8*budget)) + 3*Ystar := by
  rw [whole,add_mul,sum_mul]
  apply Nat.add_le_add_right
  have hbound := fun j (hj : j ∈ range (FieldRam.height p d (2*k))) =>
    tail_payable hv ht costs j (mem_range.mp hj)
  exact (sum_le_sum hbound).trans (by simp)

theorem tail_run_bound (hs : Limits p d n k B s w) (hn : D.Sizes n) (hd : D.Valid)
    (hk : 0 < k) (hv : S.Valid) (hB : S.total ≤ B) (ht : S.total*Y ≤ budget)
    (costs : Prices D P S k U T Y Ystar x y z unit)
    (ev : Evaluations (tailContext D P S k U) I r s w T)
    (hm : Header (tailContext D P S k U) 0 m) :
    let Q := D.tailNext P S k
    let C := tailContext D P S k U
    ∃ out t j, Run I r s w (scan C.checks T) m out t ∧
      t * Ystar ≤ FieldRam.height p d (2*k)*((x+406+y+z)*Ystar+unit*(8*budget)) + 3*Ystar ∧
      j < C.count ∧ C.row j = chooseIndex p d (2*k) C.checks ∧ Done C j out ∧
      (∀ i < j, ¬Good C i) ∧ Cached out (D.collision Q.1) Q.2.total (D.cert Q.1 k) := by
  obtain ⟨out,t,j,hr,hcost,hj,he,done,early,cache⟩ :=
    tail_scan hs hn hd hk hv hB P U T ev hm
  exact ⟨out,t,j,hr,(Nat.mul_le_mul_right _ hcost).trans (tail_whole hv ht costs),
    hj,he,done,early,cache⟩

omit [Fact p.Prime] in
theorem scaled_width {u v c : ℕ}
    (h₀ : ∀ j, S.count j ≤ c * 2^j.val) (h₁ : c ≤ (n+2)^u)
    (h₂ : 2^ell ≤ (n+2)^v) : S.total ≤ (n+2)^(v+u+v) := by
  have he : ell+1 ≤ 2^ell := Nat.lt_two_pow_self
  apply le_trans (Returns.total_initial h₀)
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (he.trans h₂) h₁) h₂

end Word3.Rank.ScanRam
