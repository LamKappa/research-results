import RP.SF165.Stop.Context
import RP.SF165.Stop.Splice

/-! Gross comparison gain from a sublist B of points which still
need genuine first arrivals. Points in S outside B have been paid
at the original prize or are true old contacts. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

variable {Y₀ : Type} {A₀ : Flow V Y₀} {z : Y₀} {d : V → ℚ}

def new (A₀ : Flow V Y₀) (B : Finset V) (z : Y₀) := B ∩ A₀.fresh z
def old (A₀ : Flow V Y₀) (S B : Finset V) (z : Y₀) := S \ new A₀ B z

omit [Fintype V] in
theorem new_value (A₀ : Flow V Y₀) (p : V → ℚ) (B : Finset V) (z : Y₀) :
    A₀.alone p B z = ∑ i ∈ new A₀ B z, p i := by
  rw [new,← sum_ite_mem]
  exact sum_congr rfl fun i _ => by by_cases h : i ∈ A₀.fresh z <;> simp [mark,h]

omit [Fintype V] in
theorem cover_old (A₀ : Flow V Y₀) (z : Y₀) (hs : B ⊆ S) (p : V → ℚ) :
    (∑ i ∈ old A₀ S B z, p i) + A₀.alone p B z = ∑ i ∈ S, p i := by
  rw [new_value,old,sum_sdiff_eq_sub (show new A₀ B z ⊆ S from inter_subset_left.trans hs),sub_add_cancel]

omit [Fintype V] in
theorem exact_old (A₀ : Flow V Y₀) (z : Y₀) (hs : B ⊆ S)
    (h : ∀ i ∈ S, i ∉ B → d i = 0) :
    (∑ i ∈ old A₀ S B z, d i) =
      ∑ i ∈ B, d i * (1-mark (i ∈ A₀.fresh z)) := by
  have he := cover_old A₀ z hs d
  rw [← sum_subset hs h] at he
  rw [sum_congr rfl (fun i (_ : i ∈ B) =>
    show d i*(1-mark (i ∈ A₀.fresh z)) = d i - d i*mark (i ∈ A₀.fresh z) by ring)]
  rw [sum_sub_distrib]
  exact eq_sub_iff_add_eq.mpr he

variable [Fintype E]

def credit (g : Net V E D) (N : Finset E) (p : V → ℚ) (A₀ : Flow V Y₀)
    (S B : Finset V) (z : Y₀) :=
  A₀.alone p B z - increment g N p (old A₀ S B z) S

def offer (g : Net V E D) (N : Finset E) (p : V → ℚ) (A₀ : Flow V Y₀)
    (S B : Finset V) (C H : ℚ) : Offer V Y₀ :=
  ⟨B,(∑ v ∈ S, p v)-C,H,credit g N p A₀ S B⟩

theorem available (hp : ∀ v, 0 ≤ p v) (hs : B ⊆ S) (g : Net V E D) (N : Finset E)
    (A₀ : Flow V Y₀) (z : Y₀) : 0 ≤ credit g N p A₀ S B z := by
  rw [credit,sub_nonneg,new_value]
  have he : S \ old A₀ S B z = new A₀ B z := by
    rw [old,sdiff_sdiff_right_self]
    exact inter_eq_right.mpr (show new A₀ B z ⊆ S from inter_subset_left.trans hs)
  have hm := increment_le (singletons g N hp (old A₀ S B z) S)
  rwa [he] at hm

theorem direct (hs : B ⊆ S) (h : ∀ v ∈ S, v ∉ B → p v = d v)
    {C T P : ℚ} (hc : C ≤ T + ∑ v ∈ S, d v)
    (hu : ∀ y, Allows g N p (old A₀ S B y) S
      (C - ∑ i ∈ old A₀ S B y, d i)) :
    Offer.Direct A₀ (offer g N p A₀ S B C P) T := by
  refine ⟨fun v => p v-d v,?_,?_⟩
  · change (∑ v ∈ B, (p v-d v)) ≤ (∑ v ∈ S, p v)-C+T
    rw [sum_subset hs (fun v hv hn => sub_eq_zero.mpr (h v hv hn)),sum_sub_distrib]
    linarith only [hc]
  intro y
  have he := exact_old (d:=fun v => p v-d v) A₀ y hs
    (fun v hv hn => sub_eq_zero.mpr (h v hv hn))
  rw [sum_sub_distrib] at he
  dsimp only [offer,credit]
  linarith only [increment_le (hu y),he,cover_old A₀ y hs p]

end
end R65.Stop.NetCost
