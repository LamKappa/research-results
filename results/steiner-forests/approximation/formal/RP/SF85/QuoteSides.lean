import RP.SF85.FaceShares
namespace Rates.Window
variable (d : Window) (m n : ℕ)

theorem first_two : d.first m n ≤ d.ask m n ∧ d.second m n ≤ d.ask m n := by
  rw [←max_le_iff]
  unfold ask
  split_ifs <;> first | exact le_max_left .. | exact le_rfl

theorem less_two (hn : m+n<2) : d.third m n ≤ d.ask m n := by
  simp only [ask,ite_eq_left hn];exact le_max_right ..

theorem both_two (hn : m+n=2) (hm : 0<m) (hp : d.pr=false) :
    d.ordinary (m-1) n + due m + R d.D - gain d.a (income d.pr m n+b₀-ω) ≤ d.ask m n := by
  simp only [ask,ite_eq_left (And.intro hn (And.intro hm hp)),ite_eq_right hn.not_lt]
  exact le_max_right ..

theorem weak_one :
    0≤d.weak m ∧ due m+(if m=1 then U d.D else 0)-gain d.a b₀ ≤ d.weak m := by
  rw [←max_le_iff]
  unfold weak
  split
  · exact le_max_left ..
  exact le_rfl

theorem weak_two (hm : m=1) : due m+R d.D-gain d.a (b₀-ω) ≤ d.weak m := by
  unfold weak
  rw [ite_eq_left hm]
  exact le_max_right ..

theorem nondecreasing (q : Response) (ht : q.t ≤ q.v) {x y : ℚ} (h : x ≤ y) :
    d.paysTwo q x ≤ d.paysTwo q y := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht)) le_rfl) Jpos.le)

theorem less_whole (q : Response) {x : ℚ} (hx : x≤1) (hv : q.v≤1)
    (hu : 0≤q.t) (ht : q.t≤q.v) (hy : 0≤d.d) :
    d.paysTwo q x ≤ W - d.b*q.v + 1 := by
  have h₀ : (q.v-q.t)*x+q.t*(1-d.d) ≤ 1 := by
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr ht) hx,hv,mul_nonneg hu hy]
  exact add_le_add le_rfl ((mul_le_of_le_one_right Jpos.le h₀).trans Jone)

end Rates.Window
