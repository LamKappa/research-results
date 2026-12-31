import BOne.FrontScan

/-! One-dimensional menu contraction for the tail, applied only to
true nonzero differences. Rejected choices are part of the scan. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne.Tail
open Finset Word3.Rank

variable {p d n K : ℕ} [Fact p.Prime] {W M : Type} (start : Finset W)
  (delta : W → Dig p d) (aim : W → Dig p n) (f : M → Row p d)
  (r : Fin n → M)

def pool := start.filter fun w => delta w ≠ 0

def survive (t : ℕ) := (pool start delta).filter fun w =>
  Front.matchesTo (fun m => f m) r t (delta w) (aim w)

theorem next (i : Fin n) (m : M) (w : W) :
    w ∈ survive start delta aim f (Function.update r i m) (i.val+1) ↔
      w ∈ survive start delta aim f r i.val ∧ f m (delta w) = aim w i := by
  simp only [survive,mem_filter,Front.next,and_assoc]

def score (i : Fin n) : Test M :=
  ⟨p,1,(survive start delta aim f r i.val).card,
    fun m => (survive start delta aim f (Function.update r i m) (i.val+1)).card⟩

variable [Fintype M]
theorem mean (h : Balanced f K) (hk : 1 ≤ K) (i : Fin n) :
    (score start delta aim f r i).Mean := by
  have h₀ := sum_trials (survive start delta aim f r i.val)
    (fun m => survive start delta aim f (Function.update r i m) (i.val+1))
    (fun m w hw => ((next start delta aim f r i m w).mp hw).1)
    p (fun _ => 1) (by
      intro w hw
      have hn : delta w ≠ 0 := (mem_filter.mp (mem_filter.mp hw).1).2
      rw [mul_one]
      exact Menu.single h hk hn (aim w i) _ fun m hm =>
        ((next start delta aim f r i m w).mp (mem_filter.mp hm).2).2)
  simpa only [Test.Mean,score,sum_const,smul_eq_mul,mul_one] using h₀

variable (order : List M) (seed : M)
def scan : ℕ → Fin n → M
  | 0 => fun _ => seed
  | t+1 =>
    let v := scan t
    if h : t < n then
      let i : Fin n := ⟨t,h⟩
      let s := score start delta aim f v i
      Function.update v i ((Test.pick s s s order).getD seed)
    else v

variable [Nonempty M]
theorem bound (h : Balanced f K) (hk : 1 ≤ K) (all : ∀ m, m ∈ order) {j : ℕ} (hj : j ≤ n) :
    let r' := scan start delta aim f order seed j
    (survive start delta aim f r' j).card * p^j ≤ 8^j * start.card := by
  induction j with
  | zero =>
    simp only [pow_zero,mul_one,one_mul]
    exact card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  | succ j ih =>
    let v := scan start delta aim f order seed j
    let i : Fin n := ⟨j,hj⟩
    have hm := mean start delta aim f v h hk i
    obtain ⟨m,h₁,h₂,_⟩ := Test.pick_complete hm hm hm order all
    have e : scan start delta aim f order seed (j+1) = Function.update v i m := by
      rw [scan,dite_eq_left (show j < n from hj)]
      change Function.update v i (Test.pick _ _ _ order |>.getD seed) = _
      rw [h₁];rfl
    rw [e]
    calc
      _ = (survive start delta aim f (Function.update v i m) (j+1)).card * p * p^j :=
        by rw [pow_succ',mul_assoc]
      _ ≤ 8 * (survive start delta aim f v j).card * p^j := Nat.mul_le_mul_right _ h₂
      _ ≤ _ := by
        rw [mul_assoc,pow_succ',mul_assoc]
        exact Nat.mul_le_mul_left _ (ih (by omega))

end BOne.Tail
