import RP.SF85.CoreControl
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

def boosted (S : Finset E) (M₀ : ℚ) (hM : 1 ≤ M₀) : Net V E D :=
  {g with cost := fun e => if e ∈ S then g.cost e else M₀*g.cost e
          nn := by
            intro e
            split
            · exact g.nn e
            exact mul_nonneg (zero_le_one.trans hM) (g.nn _)}

variable {hM : 1 ≤ M₀}

omit [Fintype V] [DecidableEq V] in
theorem raised_parts (F S : Finset E) (hM : 1 ≤ M₀) :
    (g.boosted S M₀ hM).bill F = g.bill (F ∩ S)+M₀*g.bill (F \ S) := by
  unfold bill
  rw [mul_sum,show F ∩ S = F.filter (· ∈ S) by ext; simp,
    show F \ S=F.filter (· ∉ S) by ext; simp,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [boosted]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
theorem raised_bound (F S : Finset E) (hM : 1 ≤ M₀) :
    g.bill F ≤ (g.boosted S M₀ hM).bill F ∧
    (g.boosted S M₀ hM).bill F ≤ M₀*g.bill F ∧
    M₀*g.bill (F \ S) ≤ (g.boosted S M₀ hM).bill F := by
  rw [g.raised_parts]
  have he := g.disjoint_bill (disjoint_sdiff_inter F S)
  rw [sdiff_union_inter] at he
  rw [he]
  constructor
  · rw [add_comm]
    exact add_le_add le_rfl (le_mul_of_one_le_left (g.bill_nn _) hM)
  constructor
  · rw [mul_add,add_comm]
    exact add_le_add le_rfl (le_mul_of_one_le_left (g.bill_nn _) hM)
  exact le_add_of_nonneg_left (g.bill_nn _)

omit [Fintype V] [DecidableEq V] in
theorem raised_same (hs : F ⊆ S) : (g.boosted S M₀ hM).bill F = g.bill F :=
  sum_congr rfl fun _ he => ite_eq_left (hs he)

omit [Fintype V] [DecidableEq V] in
theorem raise_path (S : Finset E) (hM : 1 ≤ M₀) (hw : g.within x y t) :
    (g.boosted S M₀ hM).within x y (M₀*t) := by
  obtain ⟨F,hw,hc⟩ := hw
  exact ⟨_,hw,(g.raised_bound F S hM).2.1.trans
    (mul_le_mul_of_nonneg_left hc (zero_le_one.trans hM))⟩

theorem raw_core [Fintype E] (hs : g.onNames A₀ S) (hM : 1 ≤ M₀)
    (ht : 0 < t) :
    ∃ Q, (g.boosted S M₀ hM).Core Q A₀ (2*M₀*t) ∧
      M₀*g.bill (Q \ S) ≤ g.bill S+(2*M₀*t)*(g.important A₀).card ∧
      ∀ x ∈ g.sites Q (g.important A₀),∀ y ∈ g.sites Q (g.important A₀),
        g.within x y t → g.walk Q x y := by
  have hp := mul_pos (zero_lt_one.trans_le hM) ht
  obtain ⟨Q,hq⟩ := (g.boosted S M₀ hM).core_exists (F:=S) hs
    (show 0 ≤ 2*M₀*t by linarith only [hp])
  have he := hq.budget (F:=S) hs
  rw [g.raised_same (Subset.refl _)] at he
  exact ⟨Q,hq,(g.raised_bound Q S hM).2.2.trans he,fun _ hx _ hy hw =>
    hq.fusion hx hy (g.raise_path _ hM hw) (by linarith only [hp])⟩

end
end R85.Net

