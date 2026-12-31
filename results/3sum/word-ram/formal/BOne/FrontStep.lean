import BOne.Front

/-! The exceptional case is charged at first power, not at second
power. The scan reads just the two totals and the a priori bound on
reverse codes. Counting exceptional pairs is unnecessary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne
open Finset Word3.Rank

variable {M I : Type} [Fintype M]

theorem sum_trials [DecidableEq I] (s : Finset I) (probes : M → Finset I)
    (small : ∀ m, probes m ⊆ s) (q : ℕ) (u : I → ℕ)
    (freq : ∀ i ∈ s, (univ.filter fun m => i ∈ probes m).card * q ≤
      2 * Fintype.card M * u i) :
    MeanBound q 1 (∑ i ∈ s, u i) (fun m => (probes m).card) := by
  have e (m : M) : (probes m).card = ∑ i ∈ s, if i ∈ probes m then 1 else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (small m)]
    simp
  unfold MeanBound
  simp_rw [e]
  rw [sum_comm,sum_mul,mul_one,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [←sum_filter]
  simpa using freq i hi

namespace Front
variable {V W B Z : Type} {p n : ℕ} [Fintype V] [Fintype W] [Fintype B]
  (D : Front V W B Z p n) {f : M → Z → ZMod p} (r : Fin n → M)

def first (D : Front V W B Z p n) (f : M → Z → ZMod p) (r : Fin n → M) (i : Fin n) : Test M :=
  ⟨p,1,(D.kept f r i.val).card,fun m => (D.kept f (Function.update r i m) (i.val+1)).card⟩

def second (D : Front V W B Z p n) (f : M → Z → ZMod p) (r : Fin n → M) (i : Fin n) : Test M :=
  ⟨p^2,1,(D.supply f r i.val).card + p * (Fintype.card B * p^(n-i.val)),
     fun m => (D.supply f (Function.update r i m) (i.val+1)).card⟩

omit [Fintype W] [Fintype B] in
theorem first_pass (menu : Menu.Uniform f) (i : Fin n) : (D.first f r i).Mean := by
  have h := sum_trials (D.kept f r i.val)
    (fun m => D.kept f (Function.update r i m) (i.val+1))
    (fun m v hv => ((D.kept_next f r i m v).mp hv).1) p (fun _ => 1) (by
      intro v _
      rw [mul_one]
      exact menu.single (D.site v) (D.need v i) _ fun m hm =>
        ((D.kept_next f r i m v).mp (mem_filter.mp hm).2).2)
  simpa only [first,Test.Mean,sum_const,smul_eq_mul,mul_one] using h

variable [Fact p.Prime]
theorem second_pass (menu : Menu.Uniform f) (i : Fin n) : (D.second f r i).Mean := by
  let u (w : W) := 1 + if D.site (D.read w) = D.post w then p else 0
  have h := sum_trials (D.supply f r i.val)
    (fun m => D.supply f (Function.update r i m) (i.val+1))
    (fun m w hw => ((D.supply_next f r i m w).mp hw).1) (p^2) u (by
      intro w _
      by_cases hs : D.site (D.read w) = D.post w
      · let I := univ.filter fun m => w ∈ D.supply f (Function.update r i m) (i.val+1)
        have hu : p ≤ u w := by simp [u,hs]
        have hsingle := menu.single (D.site (D.read w)) (D.need (D.read w) i) I
          (fun m hm => ((D.supply_next f r i m w).mp (mem_filter.mp hm).2).2.1)
        rw [pow_two,←mul_assoc]
        exact Nat.mul_le_mul hsingle hu
      · have het := menu.pair _ _ (D.need (D.read w) i) (D.ask w i)
          (univ.filter fun m => w ∈ D.supply f (Function.update r i m) (i.val+1))
          hs (fun m hm => ((D.supply_next f r i m w).mp (mem_filter.mp hm).2).2)
        simpa only [u,ite_eq_right hs,add_zero,mul_one] using het)
  have e : ∑ w ∈ D.supply f r i.val, u w ≤
      (D.supply f r i.val).card + p * (Fintype.card B * p^(n-i.val)) := by
    unfold u
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,
      mul_comm _ p]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (D.same_bound f r i.val)) _
  exact le_trans h (Nat.mul_le_mul_left _ e)

variable [Nonempty M]
theorem next_pair (menu : Menu.Uniform f) (i : Fin n) (order : List M) (all : ∀ m, m ∈ order) :
    ∃ m, Test.pick (D.first f r i) (D.second f r i) (D.first f r i) order = some m ∧
      let R := Function.update r i m
      (D.kept f R (i.val+1)).card * p ≤ 8*(D.kept f r i.val).card ∧
      (D.supply f R (i.val+1)).card * p^2 ≤
        8*((D.supply f r i.val).card + p*(Fintype.card B * p^(n-i.val))) := by
  have ha := D.first_pass r menu i
  have hb := D.second_pass r menu i
  obtain ⟨m,hm,h1,h2,_⟩ := Test.pick_complete ha hb ha order all
  exact ⟨m,hm,h1,h2⟩

end Front
end BOne
