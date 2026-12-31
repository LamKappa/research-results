import DD.Late.Bill
namespace DD.Late
open Clock Price Finset KSum Twig Budget Reduce
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {t : BTree V} {w L R : ℝ}

theorem charge_estimate (m : A.Region t) (R w L : ℝ) :
    A.last (fun U => Late.price R U t w L) ≤
      estate A R t w L - reserve*cap t w L := by
  induction t generalizing w L with
  | tip v =>
    have e : (fun U => Late.price R U (.tip v) w L) =
        (fun U => unmarked (labels (.tip v)) U*w) := by
      funext U;by_cases h : v ∈ U <;> simp [Late.price,h,unmarked]
    rw [e,Lin.times,m.locked,m.leaf,estate,cap,mul_zero,sub_zero]
  | fork v i a j b l r =>
    have u := l m.left a (near j b)
    have z := r m.right b (near i a)
    have e := budget m R w L
    simp only [Late.price,Lin.add,estate]
    dsimp only at e
    linarith only [u,z,e]

theorem final_bill (m : A.Region t) (sz : t.cost ≤ R) (hw : 0 ≤ w) (hl : 0 ≤ L)
    (outside : V) :
    A.last (due R t w outside L) ≤ estate A R t w L + L*A.load t := by
  have cost := cost_nonneg m.legal
  have z : due R t w outside L ∅ = 0 := by
    have e := none_missing (U:=∅) (R:=R) (cost.trans sz) m.legal (by simp)
    have f := charge_pos ∅ outside hl
    exact le_antisymm ((min_le_left ..).trans_eq e)
      (out_nn ((lawful (cost.trans sz) m.legal).edge hw) f)
  have g : Late.price R ∅ t w L + L * unmarked (labels t) ∅ = 0 := by
    rw [paid_empty R _ w L m.legal,unmarked,ite_eq_right (wet_empty _),mul_zero,zero_add]
  have h := A.night_le (g:=fun U => Late.price R U t w L + L*unmarked (labels t) U) z g
    (fun _ _ => exit_price m.legal sz hw hl outside _)
  rw [Lin.add,Lin.mul,m.locked] at h
  have n := mul_nonneg reserve_pos (cap_nn m.legal w L)
  linarith [charge_estimate m R w L]
end
end DD.Late
