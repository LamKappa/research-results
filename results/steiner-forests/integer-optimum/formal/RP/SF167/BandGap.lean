import RP.SF167.BandScale
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {j : V → ℕ} {D₀ k m n : ℕ}


def Separate (p : V → ℚ) (S : Finset V) :=
  ∃ A ⊂ S, A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ S \ A, gap * p x ≤ p y

theorem adjacent (hs : ¬Separate p S) (hx : x ∈ S) (hy : y ∈ S)
    (h1 : j x < n) (h2 : n ≤ j y) :
    ∃ v ∈ S, ∃ w ∈ S, j v < n ∧ n ≤ j w ∧ p w < gap * p v := by
  let A := S.filter fun v => j v < n
  have hA : A ⊂ S := ⟨filter_subset _ _,fun h => (Nat.not_lt_of_le h2) (mem_filter.mp (h hy)).2⟩
  have hn : ¬∀ v ∈ A, ∀ w ∈ S \ A, gap*p v ≤ p w :=
    fun h => hs ⟨A,hA,⟨x,mem_filter.mpr ⟨hx,h1⟩⟩,h⟩
  push Not at hn
  obtain ⟨v,hv,w,hw,he⟩ := hn
  obtain ⟨hw',hne⟩ := mem_sdiff.mp hw
  exact ⟨v,hA.1 hv,w,hw',(mem_filter.mp hv).2,
    Nat.le_of_not_gt (fun h => hne (mem_filter.mpr ⟨hw',h⟩)),he⟩

omit [DecidableEq V] in
theorem residue (a m d : ℕ) (hm : m < d) :
    ∃ n : ℕ, a ≤ n ∧ n < a+d ∧ n % d = m := by
  have hd : 0 < d := by omega
  have hmod := Nat.mod_lt a hd
  have he := Nat.mod_add_div a d
  by_cases h : a%d ≤ m
  · exact ⟨m+d*(a/d),by omega,by omega,by simp [Nat.mod_eq_of_lt hm]⟩
  · refine ⟨m+d*(a/d+1),?_,?_,by simp [Nat.mod_eq_of_lt hm]⟩ <;> rw [Nat.mul_add,Nat.mul_one] <;> omega

theorem no_gap_length (h : Scale p S j) (hs : ¬ Separate p S)
    (hm : m < D₀) (hf : ∀ v ∈ S, j v % D₀ ≠ m) (hx : x ∈ S) (hy : y ∈ S) :
    j y < j x + D₀ := by
  obtain ⟨n,h1,h2,he⟩ := residue (j x) m D₀ hm
  by_contra! h'
  have hx' : j x < n := lt_of_le_of_ne h1 (fun eq => hf _ hx (eq.symm ▸ he))
  obtain ⟨v,hv,w,hw,ha,hb,hc⟩ := adjacent hs hx hy hx' (by omega)
  have hn : n < j w := lt_of_le_of_ne hb (fun eq => hf _ hw (eq ▸ he))
  exact hc.not_ge (h.two _ hv _ hw (by omega))

theorem no_gap_value (h : Scale p S j) (hs : ¬ Separate p S) (hx : x ∈ S)
    (n : ℕ) (hy : y ∈ S) (hn : j y ≤ j x+n) :
    p y ≤ gap ^ (2*n+1) * p x := by
  induction n generalizing y with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,pow_one] at *
    rcases lt_or_eq_of_le hn with h1|h1
    · exact (h.order _ hy _ hx h1).trans (le_mul_of_one_le_left (h.pos _ hx).le gap_big)
    exact h.one _ hy _ hx h1
  | succ n ih =>
    have hmono : gap ^ (2*n+1) * p x ≤ gap ^ (2*(n+1)+1) * p x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ gap_big (by omega)) (h.pos _ hx).le
    by_cases hle : j y ≤ j x+n
    · exact (ih hy hle).trans hmono
    obtain ⟨v,hv,w,hw,hv',hw',he⟩ :=
      adjacent (j:=j) (n:=j y) hs hx hy (by omega) le_rfl
    have h1 : p y ≤ gap * p w := by
      rcases lt_or_eq_of_le hw' with h'|h'
      · exact (h.order _ hy _ hw h').trans (le_mul_of_one_le_left (h.pos _ hw).le gap_big)
      exact h.one _ hy _ hw h'
    have h2 := ih hv (by omega)
    calc
      _ ≤ gap * (gap * (gap^(2*n+1) * p x)) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (he.le.trans (mul_le_mul_of_nonneg_left h2 gap_pos.le)) gap_pos.le)
      _ = _ := by rw [show 2*(n+1)+1 = 2*n+1+2 by omega,pow_add]; ring

theorem cluster_bound (h : Scale p S j) (hs : ¬ Separate p S)
    (hm : m < D₀) (hf : ∀ v ∈ S, j v % D₀ ≠ m) (hx : x ∈ S) :
    peak p S ≤ gap ^ (2*D₀+1) * p x := by
  apply peak_le (mul_nonneg (pow_nonneg gap_pos.le _) (h.pos _ hx).le)
  intro v hv
  exact no_gap_value h hs hx D₀ hv (no_gap_length h hs hm hf hx hv).le

end Band
end
end R67.Net
