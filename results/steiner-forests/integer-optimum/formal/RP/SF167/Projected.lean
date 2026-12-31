import RP.SF167.RiskSum
import RP.SF167.PortMasks
/-! A projected demand is used ONLY in the rank proof. The returned name
is an obligation on its physical endpoints in the original graph. -/
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


def oldNames (g : Net V E D) (r : Era V E) : Net (Finset V) D D :=
  let f d := (g.block r.old (g.ask d).1,g.block r.old (g.ask d).2)
  letI := g.data.codeV
  let keyD : QCode D := ⟨fun i => QCode.word (Fintype.equivFin D i),
    fun _ _ h => (Fintype.equivFin D).injective (QCode.sep h)⟩
  ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,keyD⟩,f,f,fun _ => 0,fun _ => le_rfl⟩

def projected (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :
    Submodule Bit (Mask D) where
  carrier := {σ | ∃ c, g.closed r.old c ∧ ∀ d, g.target P F d = J → σ d = g.sig c d}
  zero_mem' := ⟨fun _ => 0,fun _ _ => rfl,by simp [Net.sig]⟩
  add_mem' := by
    rintro x y ⟨c,hc,he⟩ ⟨c',hc',he'⟩
    refine ⟨c+c',fun i hi => by simp only [Pi.add_apply,hc _ hi,hc' _ hi],?_⟩
    intro d h
    rw [Pi.add_apply,he _ h,he' _ h]
    simp only [Net.sig,Pi.add_apply]
    ring
  smul_mem' := by
    rintro a x ⟨c,hc,he⟩
    refine ⟨a • c,fun i hi => by simp only [Pi.smul_apply,hc _ hi],?_⟩
    intro d h
    rw [Pi.smul_apply,he _ h]
    simp [Net.sig,mul_sub]

omit [DecidableEq V] [Fintype D] in
theorem project_zero (h : ∀ d, g.target P F d = J → σ d = 0) (r : Era V E) :
    σ ∈ projected g P F r J :=
  ⟨fun _ => 0,fun _ _ => rfl,fun d he => by simp [h d he,Net.sig]⟩

omit [Fintype D] in
theorem project_word (ho : r.old ⊆ q.old) (hu : U ∈ g.active q.old)
    (P F : Finset E) (J : Finset V) : word g U ∈ projected g P F r J :=
  ⟨Net.tag U,fun _ hi => g.active_closed hu _ (ho hi),fun _ _ => rfl⟩

omit [DecidableEq V] [Fintype D] in
theorem lift_potential {c : V → Bit} (hc : g.closed r.old c) :
    ∃ z : Finset V → Bit, ∀ x, z (g.block r.old x)=c x := by
  let z B := if hh : ∃ x, g.block r.old x = B then c hh.choose else 0
  refine ⟨z,?_⟩
  intro x
  have hx : ∃ y, g.block r.old y = g.block r.old x := ⟨x,rfl⟩
  rw [show z (g.block r.old x)=c hx.choose from dite_eq_left hx]
  exact g.walk_const (g.block_eq.mp hx.choose_spec) hc

theorem sample_names (g : Net V E D) (P F : Finset E) (r : Era V E)
    (J : Finset V) :
    ∃ D₀ : Finset D, (∀ d ∈ D₀, g.target P F d = J ∧ waits g r d) ∧
      D₀.card ≤ count g P F r J ∧
      ∀ σ ∈ projected g P F r J, (∀ d ∈ D₀, σ d = 0) →
        ∀ d, g.target P F d=J → σ d=0 := by
  let N := (univ : Finset D).filter (fun d => g.target P F d=J ∧ waits g r d)
  let B := traffic g P F r J
  let z := oldNames g r
  have hn (d : D) (hd : d ∈ N) : (z.ends d).1 ∈ B ∧ (z.ends d).2 ∈ B := by
    obtain ⟨_,he,hw⟩ := mem_filter.mp hd
    exact ⟨owner_row.mpr ⟨d,he,hw,mem_insert_self _ _⟩,
      owner_row.mpr ⟨d,he,hw,mem_insert_of_mem (mem_singleton_self _)⟩⟩
  obtain ⟨D₀,hs,hcover,hcard⟩ := z.supplement ∅ hn
  refine ⟨D₀,fun _ hd => (mem_filter.mp (hs hd)).2,?_,?_⟩
  · exact (Nat.le_add_right _ _).trans ((hcard B (Subset.refl _)).trans card_image_le)
  · intro σ hσ h0 d he
    obtain ⟨c,hc,hv⟩ := hσ
    rw [hv d he]
    apply sub_eq_zero.mpr
    by_cases hw : g.walk r.old (g.ask d).1 (g.ask d).2
    · exact g.walk_const hw hc
    obtain ⟨l,hl⟩ := lift_potential hc
    have hcl : z.closed D₀ l := by
      intro i hi
      have h1 := (mem_filter.mp (hs hi)).2.1
      have h2 := (hv i h1).symm.trans (h0 _ hi)
      change l (g.block r.old (g.ask i).1) = l (g.block r.old (g.ask i).2)
      rw [hl,hl]
      exact sub_eq_zero.mp h2
    have hreach := hcover d (mem_filter.mpr ⟨mem_univ _,he,hw⟩)
    rw [empty_union] at hreach
    rw [← hl,← hl (g.ask d).2]
    exact z.walk_const hreach hcl

end Era
end
end R67
