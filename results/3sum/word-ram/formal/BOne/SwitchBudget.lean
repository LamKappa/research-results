import BOne.Charged

/-! Generic two-threshold dispatcher. Prove both the advertised integer
inequalities and an integral power estimate with strict slack for the
same run. The small branch is the padded-list W1 program. -/
set_option autoImplicit false
set_option exponentiation.threshold 2100000
set_option maxHeartbeats 560000
namespace BOne.Dispatch
open Word3 Word3.Ram Word3.Entry
variable {κ w d u M N : ℕ} {fast : Code}

structure Large (fast : Code) (κ w d u M N : ℕ) : Prop where
  run : ∀ n, u ≤ n → ∀ x, Admissible x n κ w →
    ∃ z s t out, 1 < z ∧ n ≤ z^Seven.unit ∧ z^(Seven.unit-2) ≤ n ∧ 2 ≤ s ∧ s ≤ limit n d ∧
      Run (x.tape n) (inputWords n) s (limit n d) fast zero out t ∧
      4*x.c ≤ s ∧ x.Answers out ∧ t ≤ M*z^Size.billTime ∧ s ≤ N*z^Size.billSpace

def Checked (c : Code) (κ w d C : ℕ) :=
  ∀ n x, Admissible x n κ w → ∃ y s t, Completion c n d x y s t ∧ x.Rows y ∧
    total n s t^10000 ≤ C*(n+2)^18158 ∧ s^100000 ≤ C*(n+2)^162883 ∧
    total n s t^1000000 ≤ C*(n+2)^1815797 ∧ s^1000000 ≤ C*(n+2)^1628824

theorem Checked.meets {C : ℕ} (h : Checked fast κ w d C) : Meets fast κ w d C := by
  intro n x hx
  obtain ⟨y,s,t,r,_,ht,hS,_⟩ := h n x hx
  exact ⟨y,s,t,r,ht,hS⟩

private theorem small_le {n t m b a c : ℕ} (h : t ≤ m) (e : m^b ≤ c) :
    t^b ≤ c*(n+2)^a :=
  (Nat.pow_le_pow_left h _).trans (e.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))

private theorem promote {n t k a b : ℕ} (h : t ≤ k*n^a) (he : k ≤ b) :
    t ≤ b*n^a := h.trans (Nat.mul_le_mul_right _ he)

private theorem combined (a b c d e f g i : ℕ) :
    ∃ L : ℕ, 0 < L ∧ a ≤ L ∧ b ≤ L ∧ c ≤ L ∧ d ≤ L ∧ e ≤ L ∧ f ≤ L ∧ g ≤ L ∧ i ≤ L :=
  ⟨a+b+c+d+e+f+g+i+1,by omega⟩

theorem attach (h : Large fast κ w d u M N) :
    ∃ d' C, 0 < d' ∧ 0 < C ∧ Checked (program u fast) κ w d' C := by
  obtain ⟨C,hC,a,b,c,i,e,f,g,j⟩ := combined
    ((M+16*N+320)^10000) (N^100000) ((M+16*N+320)^1000000) (N^1000000)
    ((shortTime u)^10000) ((Direct.directWords u)^100000)
    ((shortTime u)^1000000) ((Direct.directWords u)^1000000)
  refine ⟨coeff κ w d u fast,C,by unfold coeff degree;omega,hC,?_⟩
  intro n x hx
  by_cases he : u ≤ n
  · obtain ⟨z,s,t,y,hz,hn,hl,hs,hw,r,alloc,ok,ht,hS⟩ := h.run n he x hx
    have hm := mono n (by unfold coeff;omega : d ≤ coeff κ w d u fast)
    obtain ⟨p,q,v,l⟩ := Size.top hz hn hl ht hS
    refine ⟨y,s,t+88,complete hx hs (hw.trans hm) ?_ alloc ok,ok.rows,
      promote p a,promote q b,promote v c,promote l i⟩
    rw [ite_eq_left he]
    exact r.raise_cap hm
  · obtain ⟨y,s,t,rc,ht,hs⟩ := short hx (by omega : n < u) d fast
    exact ⟨y,s,t,rc,rc.correct.rows,small_le ht e,small_le hs f,small_le ht g,small_le hs j⟩

end BOne.Dispatch
