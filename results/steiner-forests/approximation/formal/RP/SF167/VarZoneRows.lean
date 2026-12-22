import RP.SF167.VarStaticZone
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era.Season
variable [tune : Precision]
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}

variable {Z₀ : Finset (Finset V)}

def zones (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (s : ℚ) (l : Shift) :=
  univ.image (zone g P F T s l)

def coveredBy (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (m : Finset V → ℕ)
    (s : ℚ) (l : Shift) (A : Finset (Mask D)) :=
  ∀ Z₀ ∈ zones g P F T s l, reached g P F T m Z₀ ⊆ A

def usual (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (r : Era V E)
    (C : Finset V) :=
  ∀ J, 0 < count g P F r J → chamber g r J = C →
    count g P F r J ≤ baseRank ∧ age g P F T J ≤ side*r.finish

variable {A : Finset (Mask D)}

theorem cover_row (h : coveredBy g P F T m s l A) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h0 : fits g P F m (zone g P F T s l J) r U) : word g U ∈ A :=
  h _ (mem_image_of_mem _ (mem_univ J)) (mem_filter.mpr ⟨mem_univ _,r,hr,U,hu,rfl,h0⟩)

end Era.Season
end
end R67
