import RP.SF85.CrossFees
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

namespace Board
variable (v : Board a cfg s₀ τ)

theorem b_one (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h0 : ¬a.latePoint r U) (he : a.early (word g U) J)
    (hn : g.width F (Net.tag U) = 1) (S : Finset (Mask D)) :
    (if word g U ∈ v.qualified ∩ S then min p (v.money (word g U)) else p) ≤
      (v.short S).proceeds v.full r U := by
  split
  next ht =>
    have hx := v.available (v.short S) hr hu h0 he ht (by omega)
    rw [ite_eq_right (show ¬ (g.width F (Net.tag U)=2 ∧ a.passes J U) from
      fun h => by have := h.1; omega),min_comm] at hx
    exact hx
  next ht =>
    have hh := v.absent (v.short S) hr hu h0 he ht hn
    simpa only [show (v.short S).offset=(fun _ => p) from rfl,min_self] using hh

theorem b_two (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h0 : ¬a.latePoint r U) (he : a.early (word g U) J)
    (hn : g.width F (Net.tag U) = 2) (S : Finset (Mask D)) :
    (if word g U ∈ v.qualified ∩ S then double a J U (v.money (word g U)) else 0) ≤
      (v.short S).proceeds v.full r U := by
  split
  next ht =>
    have hx := v.available (v.short S) hr hu h0 he ht hn.le
    rw [hn] at hx
    simp only [true_and] at hx
    unfold double
    rw [min_comm p]
    exact hx
  exact (v.short S).nonnegative _ hr hu

def narrows (a : Scene g P F h Y T) (c : Policy g P F T) :=
  ∀ J,c.shrink J → c.name J ∈ a.pivot J

omit [DecidableEq D] [Fintype E] in
theorem smaller {c : Policy g P F T} (hn : narrows a c) (J : Finset V) :
    a.desks c J ⊆ a.pivot J := by
  unfold desks
  split
  next h => exact singleton_subset_iff.mpr (hn _ h)
  exact Subset.rfl

theorem main_one {c : Policy g P F T} (hc : narrows a c)
    (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h0 : ¬a.latePoint r U) (he : a.early (word g U) J)
    (hn : g.width F (Net.tag U)=1) :
    p ≤ v.rootsOnly.proceeds c r U := by
  apply (v.rootsOnly.cover c).quiet hr hu (dense_one hr hu he.1 hn (v.rootsOnly.ledger c))
    (quiet _ _ h0 (a.early_at hr hu he) (smaller hc _))
  exact fun _ h => False.elim (notMem_empty _ h)

theorem main_two {c : Policy g P F T} (hc : narrows a c)
    (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (he : a.early (word g U) J) (hn : g.width F (Net.tag U)=2) (hp : ¬a.passes J U) :
    2*p ≤ v.rootsOnly.proceeds c r U := by
  apply (v.rootsOnly.cover c).no_visit hr hu rfl _ he.1 hn
  intro h₂
  apply hp
  apply h₂.trans_le
  apply Net.width_mono
  intro e hh
  obtain ⟨hf,d,hd,hm⟩ := mem_filter.mp hh
  exact mem_filter.mpr ⟨hf,d,smaller hc _ hd,hm⟩

def awaiting (a : Scene g P F h Y T) (U : Finset V) :=
  (owners g P F (word g U)).card=2 ∧ g.width F (Net.tag U)=2 ∧ ¬a.known (word g U)

theorem deferred {p₀ : Supply a cfg s₀ τ} {c : Policy g P F T} (hc : narrows a c)
    (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h0 : ¬a.latePoint r U) (hm : awaiting a U)
    (ht : p₀.eligible=∅ ∨ p₀.offset (word g U)=p) :
    p ≤ p₀.proceeds c r U := by
  obtain ⟨h₂,h₁,hx⟩ := hm
  unfold known covers at hx
  push Not at hx
  obtain ⟨J,hJ,hn⟩ := hx
  have hc' : a.cap J<count g P F r J :=
    lt_of_not_ge fun hh => hn ⟨r,hr,U,hu,rfl,hh⟩
  have he := quiet p₀ c h0 hc' (smaller hc J)
  have h₀ := (p₀.ledger c).tree_one hr hu hJ (h₁.trans h₂.symm)
  rcases ht with ht|ht
  · apply (p₀.cover c).quiet hr hu h₀ he
    intro i hi
    exact ((notMem_empty i) (ht ▸ (p₀.before c hi).1)).elim
  have hne : word g U ∉ (p₀.ledger c).entries J := by
    intro h
    have hs := (p₀.before c h).2.1.1
    rw [hs,card_singleton] at h₂
    omega
  have hh := (p₀.cover c).absent hr hu h₀ he hne
  rw [ht,min_self] at hh
  exact hh

end Board
end Scene
end Season
end Era
end
end R85
