import BOne.Endpoints
import BOne.Rates
import BOne.Assignment

/-! The cutoff dispatcher can be used with a padded grid. This adapter
leaves the large physical run as an explicit open obligation. Its
output prefix must be the given mathematical vector, including the
original positions. No part of the remaining program is supplied here. -/
set_option autoImplicit false
set_option exponentiation.threshold 2100000
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
noncomputable section
namespace BOne.Size
open Word3 Seven Entry
variable {κ p m J b n w d i j : ℕ}

theorem preserved {x : Instance} {y z : Ram.Store} (hy : x.Answers y)
    (he : ∀ r < 4*x.c, z r = y r) : x.Answers z := by
  intro k
  rw [he _ (by omega),he _ (by omega),he _ (by omega),he _ (by omega)]
  exact hy k

theorem top {z t s T S : ℕ} (hz : 1 < z) (hn : n ≤ z^unit) (hl : z^(unit-2) ≤ n)
    (ht : t ≤ T*z^billTime) (hs : s ≤ S*z^billSpace) :
    total n s (t+88)^10000 ≤ (T+16*S+320)^10000*(n+2)^18158 ∧
    s^100000 ≤ S^100000*(n+2)^162883 ∧
    total n s (t+88)^1000000 ≤ (T+16*S+320)^1000000*(n+2)^1815797 ∧
    s^1000000 ≤ S^1000000*(n+2)^1628824 := by
  obtain ⟨u,v,a,b,c,d⟩ := both_rates
  have pay := Fast.pay hz hn u v ht hs
  have he : z^(unit-2) ≤ 1*n := by rw [one_mul];exact hl
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [CPow,one_pow,mul_one] using Fast.transfer hz he pay c
  · simpa only [CPow,one_pow,mul_one] using Fast.transfer hz he hs d
  · simpa only [CPow,one_pow,mul_one] using Fast.transfer hz he pay a
  · simpa only [CPow,one_pow,mul_one] using Fast.transfer hz he hs b

namespace Plan
variable [Fact p.Prime] {T : Parameters κ p m J b} (A : Plan T)
def raw (n i C r : ℕ) :=
  charge n (Parameters.dimension κ n) (C*level p m (A.depth n)^i) r

def Observed (fast : Ram.Code) (w d C S i j : ℕ) :=
  ∀ n, A.start ≤ n → ∀ x, Admissible x n κ w →
    ∃ s t out, 2 ≤ s ∧ s ≤ limit n d ∧
      Ram.Run (x.tape n) (inputWords n) s (limit n d) fast zero out t ∧
      4*x.c ≤ s ∧ (∀ r < 4*x.c, out r = A.runValues n x r) ∧
      t ≤ A.raw n gridTime C i ∧ s ≤ A.raw n gridSpace S j

theorem combine {fast : Ram.Code} {C S : ℕ} (f : A.Observed fast w d C S i j) :
    ∃ d' M, 0 < d' ∧ 0 < M ∧ Meets (program A.start fast) κ w d' M := by
  let c₁ := (C*logCost i+16*(S*logCost j)+320)^10000
  let c₂ := (S*logCost j)^100000
  let c₃ := (shortTime A.start)^10000
  let c₄ := (Direct.directWords A.start)^100000
  let M := c₁+c₂+c₃+c₄+1
  have le : c₁ ≤ M ∧ c₂ ≤ M ∧ c₃ ≤ M ∧ c₄ ≤ M := by unfold M;omega
  refine ⟨coeff κ w d A.start fast,M,by unfold coeff degree;omega,Nat.succ_pos _,?_⟩
  intro n x hx
  by_cases hu : A.start ≤ n
  · obtain ⟨s,t,out,hs,hw,run,alloc,he,ht,hS⟩ := f n hu x hx
    have h := A.ready hu hx
    have htime : t ≤ C*logCost i*level p m (A.depth n)^billTime :=
      ht.trans (h.size.taxes (r:=digitCost) rfl h.small constants.2.2.1 le_rfl i)
    have hspace : s ≤ S*logCost j*level p m (A.depth n)^billSpace :=
      hS.trans (h.size.taxes (r:=digitCost) rfl h.small constants.2.2.1 le_rfl j)
    have hq := top h.size.level_gt h.size.lower_grid h.size.upper_grid htime hspace
    have hm := mono n (by unfold coeff;omega : d ≤ coeff κ w d A.start fast)
    refine ⟨out,s,t+88,complete hx hs (hw.trans hm) ?_ alloc
      (preserved (A.values hu hx).1 he),hq.1.trans (Nat.mul_le_mul_right _ le.1),
      hq.2.1.trans (Nat.mul_le_mul_right _ le.2.1)⟩
    rw [ite_eq_left hu]
    exact run.raise_cap hm
  · obtain ⟨out,s,t,rc,ht,hs⟩ := short hx (by omega : n < A.start) d fast
    refine ⟨out,s,t,rc,?_,?_⟩
    · exact (Nat.pow_le_pow_left ht _).trans (le.2.2.1.trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))
    · exact (Nat.pow_le_pow_left hs _).trans (le.2.2.2.trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))

end Plan
end BOne.Size
