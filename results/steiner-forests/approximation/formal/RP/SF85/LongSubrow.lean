import RP.SF85.PriorLetters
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
variable (a : Scene g P F h Y T)


def timeSolo (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :=
  ∑ r ∈ T with phase g P F r J,r.len

def kept (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :=
  (ever g P F T J 2 ∨ ever g P F T J 3) ∧ ε*age g P F T J ≤ timeSolo g P F T J

def late3 (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (r : Era V E)
    (J : Finset V) :=
  count g P F r J=3 ∧ kept g P F T J ∧ ¬prior g P F T r J

def supportAt (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (r : Era V E)
    (J : Finset V) :=
  (count g P F r J=2 ∧ kept g P F T J) ∨ late3 g P F T r J

include a
theorem larger_before {n : ℕ} (hr : r ∈ T) (he : ever g P F T J n)
    (h₂ : n=2 ∨ n=3) (h₀ : n < count g P F r J) : prior g P F T r J := by
  obtain ⟨q,hq,hs,hq'⟩ := he
  refine ⟨q,hq,le_of_not_gt (fun ht => h₀.not_ge ?_),hs,hq' ▸ h₂⟩
  exact (count_mono (a.clock.nested hq hr ht.le).1).trans_eq hq'

theorem never_two (hr : r ∈ T) (hl : late3 g P F T r J) :
    ¬ever g P F T J 2 :=
  fun he => hl.2.2 (a.larger_before hr he (.inl rfl) (by rw [hl.1];decide))

theorem expose (hr : r ∈ T) (hu : U ∈ traffic g P F r J)
    (hh : supportAt g P F T r J) (hq : q ∈ T) (hs : phase g P F q J) :
    ∃ B ∈ traffic g P F q J,word g B=g.isolate P F J (word g U) := by
  rcases hh with ⟨h₂,_⟩|hl
  · rw [two_rows a.clock hr (mem_filter.mp hu).1 (mem_filter.mp hu).2 h₂]
    exact a.last_match hq hr hs.1 h₂ hs.2
  have h₃ := hs.2.resolve_left (fun h => a.never_two hr hl ⟨q,hq,hs.1,h⟩)
  exact a.from_triple hq hr hu hs.1 h₃ hl.1 hl.2.2

theorem displayed_share (hr : r ∈ T) (hu : U ∈ traffic g P F r J)
    (hh : supportAt g P F T r J) :
    g.isolate P F J (word g U) ∈ Badge.displayed g P h periods := by
  let i := g.isolate P F J (word g U)
  have hkeep : kept g P F T J := hh.elim And.right (fun h => h.2.1)
  have h₁ : timeSolo g P F T J ≤ g.publicTime P h i := by
    rw [timeSolo,sum_filter,use_time a.clock]
    apply sum_le_sum
    intro q hq
    split
    next hs =>
      obtain ⟨B,hB,he⟩ := a.expose hr hu hh hq hs
      have hm : 1 ≤ (showing g q i).card :=
        card_pos.mpr ⟨B,mem_filter.mpr ⟨(mem_filter.mp hB).1,he⟩⟩
      exact le_mul_of_one_le_left q.pos.le (show 1≤events g q i by unfold events;exact_mod_cast hm)
    exact mul_nonneg (Nat.cast_nonneg _) q.pos.le
  have hd := hkeep.2.trans h₁
  have hl : 0<age g P F T J :=
    lt_of_lt_of_le ((a.clock.origin _ hr).1.trans_lt r.positive) (owner_age a.clock hr
      (card_pos.mpr ⟨U,hu⟩))
  have hi : i ∈ g.labels P h := Net.exposure_iff.mp ((mul_pos eps_pos hl).trans_le hd)
  have he : g.lastVisit P h i ≤ age g P F T J := by
    apply max_life a.history hi a.clock
    intro d h
    by_contra hn
    exact h (ite_eq_right hn)
  refine mem_filter.mpr ⟨hi,?_⟩
  rw [Net.x,le_div_iff₀ (Net.endpoint_pos a.history hi),show Tickets.frac periods=ε by
    norm_num [Tickets.frac,periods,ε]]
  exact (mul_le_mul_of_nonneg_left he eps_pos.le).trans hd

theorem expanded (hr : r ∈ T) (hu : U ∈ traffic g P F r J)
    (hh : supportAt g P F T r J) (hx : g.x P h (word g U) ≤ 1)
    (ho : word g U ∉ Badge.omitted g P h periods) :
    g.isolate P F J (word g U) ∈ Parcel.rights g P h (word g U) := by
  apply Badge.discover (appears_public a.clock hr (mem_filter.mp hu).1) hx ho
    (a.displayed_share hr hu hh)
  intro d hd he
  simp [Net.isolate,he] at hd
end Scene

end Season
end Era
end
end R85
