import RP.SF167.ThirdSite
namespace R67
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

namespace Tracks
open Clusters
variable {d' : D} {v v' z₀ : V} {w₀ : Finset V} {p₀ : Bool → V}


def path (v v' : V) : Bool → V := fun b => if b then v' else v

def Span (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (p : Bool → Bool → V) :=
  (∀ j,follows g P F T J (p j)) ∧ ∀ r ∈ T,∀ U ∈ traffic g P F r J,
    count g P F r J ≤ 3 → ∃ j,strikes g r U (p j)

variable (hc : ActualClock g P F h Y T)
include hc

theorem watch (hr : r ∈ T) (ht : r.finish ≤ age g P F T J)
    (hmin : ∀ q ∈ T, atMost g P F q J 3 → r.finish ≤ q.finish)
    (h : count g P F r J ≤ 3)
    (hv : post g r v ∈ traffic g P F r J) (hv' : post g r v' ∈ traffic g P F r J)
    (hz : z ∈ T) (h₁ : ∀ q ∈ T, atMost g P F q J 3 → q.finish ≤ z.finish)
    (h₂ : post g z v ≠ post g z v') :
    follows g P F T J (path v v') := by
  constructor
  · intro q hq hq'
    have hsub := (hc.nested hr hq (hmin q hq hq')).1
    constructor
    · intro i
      cases i
      · exact survive hsub h hq'.1 hv
      exact survive hsub h hq'.1 hv'
    exact fun he => h₂ (keep (hc.nested hq hz (h₁ q hq hq')).1 he)
  intro q hq hq' i j
  have hs := (hc.nested hr hq (ht.trans hq'.le)).1
  have he := coalesce hs h (mt (age_test hc hq).mp hq'.not_ge) hv hv'
  cases i <;> cases j <;> simp [path,he]

theorem draw (hr : r ∈ T) (hr' : atMost g P F r J 3)
    (hmin : ∀ q ∈ T, atMost g P F q J 3 → r.finish ≤ q.finish)
    (hz : z ∈ T) (hz' : atMost g P F z J 3)
    (hmax : ∀ q ∈ T, atMost g P F q J 3 → q.finish ≤ z.finish) :
    ∃ p, Span g P F T J p := by
  obtain ⟨d,hd,_,hkeep⟩ := last_active hc (J:=J) ⟨r,hr,hr'.1⟩
  have hw := hkeep _ hr hr'.1
  have hw' := hkeep _ hz hz'.1
  let v := (g.ask d).1
  let w := (g.ask d).2
  have hne : post g z v ≠ post g z w := mt g.block_eq.mp hw'
  obtain ⟨x,hx,hx'⟩ := add_third hr'.2 hd hw
  have hA : post g r v ∈ traffic g P F r J := owner_row.mpr ⟨d,hd,hw,mem_insert_self ..⟩
  have hB : post g r w ∈ traffic g P F r J := owner_row.mpr ⟨d,hd,hw,mem_insert_of_mem
    (mem_singleton_self _)⟩
  have hstep := owner_age hc hr hr'.1
  have ha := watch hc hr hstep hmin hr'.2 hA hB hz hmax hne
  obtain ⟨u,hu,hux⟩ : ∃ u,post g r u ∈ traffic g P F r J ∧ post g z x≠post g z u := by
    by_cases h : post g z x=post g z v
    · exact ⟨w,hB,by rwa [h]⟩
    exact ⟨v,hA,h⟩
  have hb := watch hc hr hstep hmin hr'.2 hx hu hz hmax hux
  let ps := fun j : Bool => if j then path x u else path v w
  refine ⟨ps,fun j => ?_,?_⟩
  · cases j
    · exact ha
    exact hb
  intro q hq U hu hh
  have h0 : 0 < count g P F q J := card_pos.mpr ⟨U,hu⟩
  have hs := (hc.nested hr hq (hmin q hq ⟨h0,hh⟩)).1
  rcases mem_insert.mp (three_later hs hx' hu) with h|h
  · exact ⟨true,false,h.symm⟩
  rcases mem_insert.mp h with h|h
  · exact ⟨false,false,h.symm⟩
  exact ⟨false,true,(mem_singleton.mp h).symm⟩
end Tracks
end Season
end Era
end
end R67
