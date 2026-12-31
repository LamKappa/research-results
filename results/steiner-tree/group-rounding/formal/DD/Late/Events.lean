import DD.Late.Bill
import DD.Late.Profile
import DD.Budget.Box
/-! A supported joint event pays a constant height throughout the
reservation. Its mass can be lower-bounded before excluding a fully
unmarked receiver. -/
namespace DD.Late
open Clock Finset KSum Price Budget Twig
noncomputable section
variable {V ι : Type} [DecidableEq V]
variable {A : World V ι} {f : Finset V → ℝ} {B C X : Finset V} {H r F : ℝ}

def together (B C S : Finset V) : ℝ := live B S * live C S
theorem ev_zero (B C : Finset V) : together B C ∅ = 0 := by
  simp [together,live,clear]

theorem together_le (h : A.Saving f H) {l : ℝ} (u : 0 < l) (sub : X ⊆ A.U)
    (ne : X.Nonempty)
    (cover : ∀ S, ¬Disjoint B S → ¬Disjoint C S → ¬X ⊆ S → l ≤ f S) :
    A.last (together B C) - I (A.μ X) ≤ A.mass f l := by
  have a0 : unmarked X ∅ = 0 :=
    ite_eq_right fun s => ne.ne_empty (subset_empty.mp s)
  rw [← A.last_miss sub ne,sub_le_iff_le_add,World.mass,←Lin.add]
  refine A.night_le (ev_zero ..) ?_ ?_
  · rw [a0,h.zero,upto,ite_eq_right u.not_ge,add_zero]
  intro S _
  have z : 0 ≤ unmarked X S := by unfold unmarked; split <;> norm_num
  have p := upto_nonneg (f S) l
  by_cases b : Disjoint B S
  · rw [together,live,clear,ite_eq_left b,sub_self,zero_mul];linarith
  by_cases c : Disjoint C S
  · simp only [together,live,clear,ite_eq_left c,sub_self,mul_zero]
    exact add_nonneg p z
  simp only [together,live,clear,ite_eq_right b,ite_eq_right c,sub_zero,one_mul]
  by_cases d : X ⊆ S
  · rw [unmarked,ite_eq_left d];linarith
  rw [upto,ite_eq_left (cover _ b c d)];linarith

theorem joint_bank (h : A.Saving f H) (nr : 0 ≤ r) (nf : 0 ≤ F)
    (sub : X ⊆ A.U) (ne : X.Nonempty)
    (cover : ∀ S, ¬Disjoint B S → ¬Disjoint C S → ¬X ⊆ S → r ≤ f S)
    {p : ℝ} (fee : p ≤ A.last (together B C) - I (A.μ X)) (upper : p ≤ F) :
    p*r ≤ A.bank f F := by
  refine (mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) p) nr).trans ?_
  have out : Budget.Bound (A.cutback f F) H F :=
    ⟨(fun l _ u => by rw [World.cutback,h.beyond u,min_eq_right nf]),
      fun _ l => ⟨le_min nf (h.bound l).1,min_le_left ..⟩⟩
  rw [show max 0 p*r = width (fun t => max 0 p*upto r t) by rw [Lin.mul,paid_upto nr]]
  refine ((Budget.Bound.bar r).scale (le_max_left (0:ℝ) p)).compare out ?_
  intro t ht
  rw [upto];split
  · rename_i le;rw [mul_one]
    exact max_le (out.nonneg ht) (le_min upper (fee.trans (together_le h ht sub ne
      fun S b c d => le.trans (cover S b c d))))
  · rw [mul_zero];exact out.nonneg ht

theorem independent_lower {u : ℝ} {g : ℝ → ℝ}
    (val : Tail Price.cut g u)
    (le : ∀ t, Price.cut ≤ t → g t ≤ visits A B t * visits A C t) :
    u ≤ A.last (together B C) := by
  rw [A.night_pay (ev_zero ..)]
  apply val.le (evaluate A.rates.toCover (Subset.refl _) (ev_zero ..) Price.cut)
  intro t ht
  exact (le t ht).trans (A.positive_joint (cut_pos.le.trans ht) (live_mono B) (live_mono C))
end
end DD.Late
