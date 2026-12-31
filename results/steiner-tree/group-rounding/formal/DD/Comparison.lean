import DD.Integral
import DD.Association

/-! Exact equality between the executable containment sum and the
integrated optimal comparison price, including the infinite time tail. -/
namespace DD.Clock
open Filter Finset
open scoped Topology
noncomputable section
variable {l r u v : ℝ} {f g : ℝ → ℝ}

theorem Tail.zero : Tail l (fun _ => 0) 0 :=
  ⟨fun _ => 0,fun t => by simpa using hasDerivAt_const t (0:ℝ),rfl,tendsto_const_nhds⟩

theorem Tail.add (a : Tail l f u) (b : Tail l g v) : Tail l (fun t => f t + g t) (u+v) := by
  obtain ⟨F,hF,rfl,hF'⟩ := a
  obtain ⟨G,hG,rfl,hG'⟩ := b
  refine ⟨fun t => F t + G t,fun t => ?_,rfl,?_⟩
  · rw [neg_add]; exact (hF t).add (hG t)
  · simpa only [add_zero] using hF'.add hG'

theorem Tail.scale (a : Tail l f u) (b : ℝ) : Tail l (fun t => b*f t) (b*u) := by
  obtain ⟨F,hF,rfl,hF'⟩ := a
  refine ⟨fun t => b*F t,fun t => ?_,rfl,?_⟩
  · rw [← mul_neg]; exact (hF t).const_mul b
  · simpa using hF'.const_mul b

theorem Tail.le (a : Tail l f u) (b : Tail l g v)
    (h : ∀ t, l ≤ t → f t ≤ g t) : u ≤ v := by
  obtain ⟨F,hF,rfl,hF'⟩ := a
  obtain ⟨G,hG,rfl,hG'⟩ := b
  have ar (t : ℝ) (ht : l ≤ t) : F l - F t ≤ G l - G t :=
    Area.le (f:=f) (g:=g) ⟨F,hF,rfl⟩ ⟨G,hG,rfl⟩ ht (fun p hp _ => h p hp)
  have ub := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x:=F l)).sub hF') ((tendsto_const_nhds (x:=G l)).sub hG')
    (eventually_atTop.2 ⟨l,ar⟩)
  simpa using ub

theorem Tail.sum {ι : Type} (A : Finset ι) (F : ι → ℝ → ℝ) (z : ι → ℝ)
    (h : ∀ i ∈ A, Tail l (F i) (z i)) : Tail l (fun t => ∑ i ∈ A, F i t) (∑ i ∈ A, z i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Tail.zero
  | @insert i A hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j m => h j (mem_insert_of_mem m)))

variable {V I : Type} [DecidableEq V] {J : Finset I} {G : I → Finset V} {x : I → ℝ}
    {U A : Finset V} {q q' : Finset V → ℝ}

/-- Expected future residual at a deterministic switch time. -/
def future (J : Finset I) (G : I → Finset V) (x : I → ℝ) (q : Finset V → ℝ)
    (A : Finset V) (l : ℝ) :=
  ∑ B ∈ A.powerset, coeff q B * (decay (mu J G x B) l / mu J G x B)

theorem evaluate (hc : Cover J G x U) (ha : A ⊆ U) (empty : q ∅ = 0) (l : ℝ) :
    Tail l (fun t => avg J G x t A q) (future J G x q A l) := by
  refine Tail.sum A.powerset (fun B t => coeff q B * decay (mu J G x B) t)
    (fun B => coeff q B * (decay (mu J G x B) l / mu J G x B)) ?_
  intro B hB
  by_cases hb : B.Nonempty
  · have pos := zero_lt_one.trans_le (hc.lower ((mem_powerset.mp hB).trans ha) hb)
    exact (tail_decay pos l).scale _
  · rw [not_nonempty_iff_eq_empty.mp hb,coeff_empty,empty]
    simpa only [zero_mul] using (Tail.zero (l:=l))

@[simp] theorem future_start : future J G x q A 0 = value J G x q A := by
  simp only [future,value,decay_start,div_eq_mul_inv,one_mul]

theorem integration (hc : Cover J G x U) (ha : A ⊆ U) (empty : q ∅ = 0) :
    Tail 0 (fun t => avg J G x t A q) (value J G x q A) := by
  rw [← future_start]
  exact evaluate hc ha empty _

theorem future_mono (hc : Cover J G x U) (ha : A ⊆ U) (empty : q ∅ = 0)
    (empty' : q' ∅ = 0) (hl : 0 ≤ l) (le : ∀ B ⊆ A, q B ≤ q' B) :
    future J G x q A l ≤ future J G x q' A l :=
  (evaluate hc ha empty l).le (evaluate hc ha empty' l)
    (fun _ ht => avg_mono hc.nonneg (hl.trans ht) le)

theorem value_mono (hc : Cover J G x U) (ha : A ⊆ U) (empty : q ∅ = 0)
    (empty' : q' ∅ = 0) (le : ∀ B ⊆ A, q B ≤ q' B) :
    value J G x q A ≤ value J G x q' A := by
  simpa only [future_start] using future_mono hc ha empty empty' le_rfl le

theorem split_time (hc : Cover J G x U) (ha : A ⊆ U) (empty : q ∅ = 0) (l : ℝ) :
    Area 0 l (fun t => avg J G x t A q)
      (value J G x q A - future J G x q A l) :=
  (integration hc ha empty).area (evaluate hc ha empty _)

end
end DD.Clock
