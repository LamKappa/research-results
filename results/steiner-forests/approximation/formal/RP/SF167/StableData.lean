import RP.SF167.Saturate
namespace R67.Split
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E T M R D : Finset I} {A B S Y : Finset V} {r x y : V} {i : I}
    {p d : V → ℚ} {w : I → ℚ} {t : ℚ}


structure Sturdy (s : I → Finset V) (E M : Finset I) (A : Finset V)
    (p : V → ℚ) (w : I → ℚ) (r : V) : Prop where
  compatible : Nested s E
  root : r ∈ A ∨ p r = 0
  rooted : ∀ i ∈ E, r ∉ s i
  prizes : ∀ v ∈ A, 0 < p v ∧ p v ≤ p r
  positive : ∀ i ∈ E, 0 < w i
  marked : M ⊆ E
  pair : ∀ i ∈ M, ∃ x ∈ A, ∃ y ∈ A,
      UniquePair s E i x y ∧ w i ≤ p x ∧ w i ≤ p y
  stable : ∀ R ⊆ E, ∃ B ⊆ A, Apart s R B ∧ (∑ i ∈ R, w i) + p r ≤ ∑ v ∈ B, p v

structure Prices (s : I → Finset V) (E M : Finset I) (A : Finset V)
    (p : V → ℚ) (w : I → ℚ) (r : V) (Y : Finset V) (d : V → ℚ) : Prop where
  winners : Y ⊆ A
  distinct : Apart s E Y
  bound : ∀ v ∈ A, d v ≤ p v
  pos : ∀ v, 0 ≤ d v
  absent : ∀ v ∉ Y, d v = 0
  total : p r + ((∑ i ∈ E, w i)+(∑ i ∈ M, w i))/2 ≤ ∑ v ∈ A, d v
  rebate : ∀ S ⊆ Y, S.Nonempty → ∃ u ∈ S, ∃ R ⊆ E, Apart s R S ∧
    ∀ B ⊆ A, Untouched s R S B →
      (∑ v ∈ S, d v) - d u + (∑ v ∈ B, p v) ≤ ∑ i ∈ R, w i

omit [DecidableEq V] in
theorem Sturdy.witness (h : Sturdy s E M A p w r) : Witnessed s E M A := by
  intro i hi
  obtain ⟨x,hx,y,hy,he,_⟩ := h.pair i hi
  exact ⟨x,hx,y,hy,he⟩

omit [DecidableEq V] in
theorem Sturdy.nonneg (h : Sturdy s E M A p w r) : 0 ≤ p r :=
  h.root.elim (fun hr => (h.prizes _ hr).1.le) (fun he => he.ge)

theorem Sturdy.nontrivial (h : Sturdy s E M A p w r) (hi : i ∈ E) :
    (side s A i).Nonempty := by
  by_contra he
  have h0 (x) (hx : x ∈ A) : x ∉ s i := fun hi' => he ⟨x,mem_inter.mpr ⟨hx,hi'⟩⟩
  obtain ⟨B,hb,ha,hs⟩ := h.stable {i} (singleton_subset_iff.mpr hi)
  have hc : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    apply ha _ hx _ hy
    intro j hj
    have hj' := mem_singleton.mp hj
    subst j
    exact iff_of_false (h0 _ (hb hx)) (h0 _ (hb hy))
  have hle : (∑ v ∈ B, p v) ≤ p r := calc
    _ ≤ ∑ _v ∈ B, p r := sum_le_sum (fun _ hv => (h.prizes _ (hb hv)).2)
    _ = (B.card:ℚ)*p r := by simp
    _ ≤ p r := mul_le_of_le_one_left h.nonneg (by exact_mod_cast hc)
  rw [sum_singleton] at hs
  linarith only [hs,hle,h.positive i hi]

omit [DecidableEq V] in
theorem Sturdy.noRoot (h : Sturdy s E M A p w r) (hr : r ∉ A) :
    A=∅ ∧ E=∅ ∧ M=∅ ∧ p r=0 := by
  have hz := h.root.resolve_left hr
  have ha : A=∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    have hh := h.prizes v hv
    linarith
  have he : E=∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨B,hb,_,hs⟩ := h.stable {i} (singleton_subset_iff.mpr hi)
    have hbe : B=∅ := Subset.antisymm (show B ⊆ ∅ by rw [← ha]; exact hb) (empty_subset _)
    rw [sum_singleton,hbe,sum_empty,hz,add_zero] at hs
    exact (h.positive _ hi).not_ge hs
  exact ⟨ha,he,Subset.antisymm (show M ⊆ ∅ by rw [← he]; exact h.marked) (empty_subset _),hz⟩

omit [DecidableEq I] in
theorem sum_live {f : V → ℚ} (h : ∀ v ∈ S, v ∉ A → f v=0) :
    ∑ v ∈ S, f v = ∑ v ∈ S ∩ A, f v :=
  (sum_subset inter_subset_left (fun _ hv h' => h _ hv
    (fun ha => h' (mem_inter.mpr ⟨hv,ha⟩)))).symm

variable {X : Type} [DecidableEq X]
def live (B : Finset X) (f : X → ℚ) := B.filter fun x => 0 < f x

omit [DecidableEq X] in
theorem live_sub (B : Finset X) (f : X → ℚ) : live B f ⊆ B := filter_subset _ _

omit [DecidableEq X] in
theorem dead_zero {B : Finset X} {f : X → ℚ} {x : X}
    (h : ∀ v ∈ B, 0 ≤ f v) (hx : x ∈ B) (hd : x ∉ live B f) : f x = 0 :=
  le_antisymm (not_lt.mp (fun hp => hd (mem_filter.mpr ⟨hx,hp⟩))) (h x hx)

omit [DecidableEq X] in
theorem sum_surviving {B : Finset X} {f : X → ℚ} (h : ∀ v ∈ B, 0 ≤ f v) :
    ∑ v ∈ B, f v = ∑ v ∈ live B f, f v :=
  (sum_subset (live_sub _ _) (fun _ hv => dead_zero h hv)).symm

end
end R67.Split
