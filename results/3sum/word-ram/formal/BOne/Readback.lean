import BOne.Simultaneous

/-!
The signed-layer answers and their exact correction. The readout uses
explicit coset names. An orbit need not be free, nor all tags occupied.
Uniqueness is required only of the pair (representative, selected tag).
-/
noncomputable section
set_option autoImplicit false
namespace BOne
open Shell BOne.Flag Finset
open scoped Classical

structure Names (P O G : Type) where
  orbit : P → O
  tag : P → G
  separate : ∀ {p q}, orbit p = orbit q → tag p = tag q → p = q

namespace Names

variable {P O K V : Type} {s J b : ℕ} [Field K] [AddCommGroup V] [Module K V]
  (N : Names P O (Fin s → Grid V J)) (g : Change K V J)

abbrev Keys (O V : Type) (i : Shape J s) :=
  O × ((k : Fin s) → Fin (gap (i k)) → V)

def key (i : Shape J s) (p : P) : Keys O V i :=
  (N.orbit p, fun k => tail (i k) (g (N.tag p k)))

def gain (b : ℕ) (d : Fin s → Grid V J) : ℤ := (depth g).value b d

theorem gain_zero (hb : 0 < b) : gain g b (0 : Fin s → Grid V J) = 1 :=
  (depth g).zero hb

theorem gain_sym (b : ℕ) (d : Fin s → Grid V J) : gain g b (-d) = gain g b d := by
  have h : (depth g).rank ∘ (-d) = (depth g).rank ∘ d :=
    funext fun _ => depth_neg _ _
  rw [gain,gain,Depth.value,Depth.value,h]

theorem key_iff (i : Shape J s) (p q : P) :
    N.key g i q = N.key g i p ↔
      N.orbit q = N.orbit p ∧ ∀ k, (depth g).rank ((N.tag q - N.tag p) k) ≤ i k := by
  unfold key
  rw [Prod.mk.injEq,funext_iff]
  simp only [coset, Pi.sub_apply]

def share (i : Shape J s) (p q : P) : ℤ :=
  if N.key g i q = N.key g i p then 1 else 0

theorem share_value (i : Shape J s) (p q : P) :
    N.share g i p q =
    if N.orbit q = N.orbit p then cell ((depth g).rank ∘ (N.tag q - N.tag p)) i else 0 := by
  simp only [share,key_iff,cell_flag,Function.comp_apply]
  split_ifs <;> tauto

variable [Fintype P]

/-- A single layer sum indexed by an explicit representative and all suffixes. -/
def box (i : Shape J s) (v : P → ℤ) (l : Keys O V i) : ℤ :=
  ∑ q : P, if N.key g i q = l then v q else 0

def folded (b : ℕ) (v : P → ℤ) (p : P) : ℤ :=
  ∑ i : Shape J s, coeff b i * N.box g i v (N.key g i p)

theorem folded_kernel (b : ℕ) (v : P → ℤ) (p : P) :
    N.folded g b v p =
    ∑ q, if N.orbit q = N.orbit p then gain g b (N.tag q - N.tag p)*v q else 0 := by
  unfold folded box
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have e (i : Shape J s) :
      coeff b i * (if N.key g i q = N.key g i p then v q else 0) =
        coeff b i * N.share g i p q * v q := by
    unfold share;split <;> simp
  simp_rw [e,share_value]
  by_cases h : N.orbit q = N.orbit p
  · simp only [h,ite_true,←sum_mul,gain,Depth.value,kernel]
  · simp [h]

/-- Same orbit, exact selected displacement. All collisions of
physical words with a different tag are rejected by this predicate. -/
def hit (d : Fin s → Grid V J) (p q : P) : Prop :=
  N.orbit q = N.orbit p ∧ N.tag q - N.tag p = d

omit [Fintype P] in
theorem hit_unique {d : Fin s → Grid V J} {p u v : P} (hu : N.hit d p u) (hv : N.hit d p v) :
    u = v :=
  N.separate (hu.1.trans hv.1.symm) (sub_left_inj.mp (hu.2.trans hv.2.symm))

omit [Fintype P] in
theorem hit_zero (p q : P) : N.hit 0 p q ↔ q = p := by
  constructor
  · exact fun h => N.separate h.1 (sub_eq_zero.mp h.2)
  · rintro rfl;exact ⟨rfl,sub_self _⟩

variable [Fintype V]

def adjust (b : ℕ) (v : P → ℤ) (p : P) : ℤ :=
  ∑ d ∈ (depth g).live b s, ∑ q : P, if N.hit d p q then gain g b d * v q else 0

/-- There is exactly one correction for each off-diagonal contributing
point. Zero tail values or signed cancellation never affect this identity. -/
theorem recover (hb : 0 < b) (v : P → ℤ) (p : P) :
    N.folded g b v p - N.adjust g b v p = v p := by
  have e : v p = ∑ q : P, if q = p then v q else 0 := by simp
  rw [folded_kernel,adjust,sum_comm (s:=(depth g).live b s),←sum_sub_distrib]
  refine Eq.trans ?_ e.symm
  refine sum_congr rfl fun q _ => ?_
  have sub :
      (∑ d ∈ (depth g).live b s, if N.hit d p q then gain g b d * v q else 0) =
      if N.orbit q = N.orbit p then
        (if N.tag q - N.tag p ∈ (depth g).live b s then gain g b (N.tag q - N.tag p)*v q else 0)
      else 0 := by
    by_cases ho : N.orbit q = N.orbit p
    · simp only [hit,ho,true_and,ite_true,sum_ite_eq]
    · simp [hit,ho]
  rw [sub]
  by_cases he : q = p
  · subst q
    simp [Depth.live, gain_zero g hb]
  rw [ite_eq_right he]
  by_cases ho : N.orbit q = N.orbit p
  · have hn : N.tag q - N.tag p ≠ 0 :=
      fun h => he (N.separate ho (sub_eq_zero.mp h))
    by_cases hz : gain g b (N.tag q - N.tag p) = 0
    · simp [ho,hz]
    · have hv : N.tag q - N.tag p ∈ (depth g).live b s :=
        mem_filter.mpr ⟨mem_univ _,hn,hz⟩
      simp [ho,hv]
  · simp [ho]

end Names
end BOne
