import Word3.WordLimit
import Word3.Scale

/-! Reduction to the explicitly charged large-input branch.
This module does not assert the existence of that branch. -/
namespace Word3.Entry
open Ram

def program (u : ℕ) (fast : Code) := gate u fast Direct.code

def coeff (κ h d u : ℕ) (fast : Code) :=
  degree κ h+d+u+(program u fast).size

/-- Interface implemented by Word3.Main.large. z is a proof witness for the rounded
geometric scale. It is not an additional input register. -/
structure LargeRun (fast : Code) (κ h d u unit T S : ℕ) : Prop where
  run : ∀ n, u ≤ n → ∀ x, Admissible x n κ h →
    ∃ z s t out, Scale.Fits unit n z ∧ 2 ≤ s ∧ s ≤ limit n d ∧
      Run (x.tape n) (inputWords n) s (limit n d) fast zero out t ∧
      4*x.c ≤ s ∧ x.Answers out ∧ t ≤ T*z^29370900 ∧ s ≤ S*z^26606700

variable {x : Instance} {n u κ h d unit T S : ℕ} {fast : Code}

theorem complete (hx : Admissible x n κ h) {t s : ℕ} {out : Store}
    (hs : 2 ≤ s) (hsw : s ≤ limit n (coeff κ h d u fast))
    (run : Run (x.tape n) (inputWords n) s (limit n (coeff κ h d u fast))
      (if u ≤ n then fast else Direct.code) zero out t)
    (alloc : 4*x.c ≤ s) (ans : x.Answers out) :
    Completion (program u fast) n (coeff κ h d u fast) x out s (t+88) := by
  have hp := original hx (by unfold coeff;omega : degree κ h ≤ coeff κ h d u fast)
  have hu := (fixed_le n u).trans (mono n (by unfold coeff;omega : u ≤ coeff κ h d u fast))
  have hc := (fixed_le n (program u fast).size).trans
    (mono n (by unfold coeff;omega : (program u fast).size ≤ coeff κ h d u fast))
  refine ⟨hc,hsw,hp.2,hp.1,?_,alloc,ans⟩
  exact branch hs (by have := hp.2; unfold inputWords at *;omega) hu run

def shortTime (u : ℕ) := total u (Direct.directWords u) (Direct.directTime u+88)

theorem short (hx : Admissible x n κ h) (hu : n < u) (d : ℕ) (fast : Code) :
    ∃ out s t, Completion (program u fast) n (coeff κ h d u fast) x out s t ∧
      total n s t ≤ shortTime u ∧ s ≤ Direct.directWords u := by
  have hw := widen (n:=n) (by unfold coeff;omega : degree κ h ≤ coeff κ h d u fast)
  have hz : Fits (limit n (coeff κ h d u fast)) zero := by intro j;exact Nat.zero_le _
  obtain ⟨out,t,run,ht,ans⟩ := Direct.run hx hw hz
  refine ⟨out,Direct.directWords n,t+88,complete hx (by unfold Direct.directWords;omega)
    hw.control ?_ (by unfold Direct.directWords;have := hx.lengthC; omega) ans,?_,?_⟩
  · rw [ite_eq_right (Nat.not_le_of_lt hu)]
    exact run
  · have ht' := ht.trans ((Direct.time_bound hx).trans (clock_direct hu.le))
    unfold shortTime total inputWords Direct.directWords
    omega
  · unfold Direct.directWords;omega

theorem aggregate {z t s r q : ℕ} (h0 : Scale.reserve ≤ r) (h2 : q ≤ r) (hz : Scale.Fits unit n z)
    (ht : t ≤ T*z^r) (hs : s ≤ S*z^q) :
    total n s (t+88) ≤ (T+16*S+320)*z^r := by
  have hn := hz.enough.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hz.positive)
    h0)
  have hs' := hs.trans (Nat.mul_le_mul_left S (Nat.pow_le_pow_right
    (Nat.zero_lt_of_lt hz.positive) h2))
  have h1 := Nat.pow_pos (Nat.zero_lt_of_lt hz.positive) (n := r)
  unfold total inputWords
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 16]
  omega

theorem raise {a m u q j : ℕ} (h : a ≤ m * q^j) (hc : m ≤ u) : a ≤ u * q^j :=
  h.trans (Nat.mul_le_mul_right _ hc)

private theorem four_le (a b c d : ℕ) :
    a ≤ a+b+c+d+1 ∧ b ≤ a+b+c+d+1 ∧ c ≤ a+b+c+d+1 ∧ d ≤ a+b+c+d+1 := by omega

private theorem below {a b c j k n : ℕ} (hab : a ≤ b) (h : b^j ≤ c) :
    a^j ≤ c*(n+2)^k := (Nat.pow_le_pow_left hab _).trans (h.trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))

set_option exponentiation.threshold 20000 in
theorem wrap (hf : LargeRun fast κ h d u unit T S) :
    ∃ d' C, 0 < d' ∧ 0 < C ∧ Solves (program u fast) κ h d' C := by
  let C₁ := (T+16*S+320)^10000 * (unit^Scale.reserve)^18357
  let C₂ := S^1000 * (unit^Scale.reserve)^1663
  let C₃ := (shortTime u)^10000
  let C₄ := (Direct.directWords u)^1000
  let C := C₁+C₂+C₃+C₄+1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := four_le C₁ C₂ C₃ C₄
  refine ⟨coeff κ h d u fast, C, by unfold coeff degree;omega, Nat.succ_pos _,?_⟩
  intro n x hx
  by_cases hu : u ≤ n
  · obtain ⟨z,s,t,out,hz,hs,hw,r,alloc,ans,ht,hS⟩ := hf.run n hu x hx
    have hm := mono n (by unfold coeff;omega : d ≤ coeff κ h d u fast)
    refine ⟨out,s,t+88,complete hx hs (hw.trans hm) ?_ alloc ans,?_,?_⟩
    · rw [ite_eq_left hu]; exact r.raise_cap hm
    · have agg := aggregate (by decide : Scale.reserve ≤ 29370900)
        (by decide : 26606700 ≤ 29370900) hz ht hS
      exact raise (Scale.to_time hz agg) h₁
    · exact raise (Scale.to_space hz hS) h₂
  · obtain ⟨out,s,t,r,ht,hs⟩ := short hx (by omega : n < u) d fast
    refine ⟨out,s,t,r,?_,?_⟩
    · exact below ht h₃
    · exact below hs h₄

end Word3.Entry
