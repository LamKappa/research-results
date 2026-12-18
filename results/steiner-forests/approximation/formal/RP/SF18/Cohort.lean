import RP.SF18.AgeBuckets
namespace RSF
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


def chamber (g : Net V E D) (r : Era V E) (J : Finset V) :=
  J.biUnion (g.overlay.block r.cmp)

omit [Fintype D] in
theorem chamber_mono (hm : r.cmp ⊆ q.cmp)
    (hs : chamber g r J ⊆ chamber g r J') : chamber g q J ⊆ chamber g q J' := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
  obtain ⟨z,hz,hyz⟩ := mem_biUnion.mp (show y ∈ chamber g r J' from
    hs (mem_biUnion.mpr ⟨y,hy,g.overlay.block_self _ _⟩))
  exact mem_biUnion.mpr ⟨z,hz,g.overlay.in_block.mpr (g.overlay.walk_trans
    (g.overlay.in_block.mp hxy) (g.overlay.lift_walk (g.overlay.in_block.mp hyz) hm))⟩

omit [Fintype D] in
theorem chamber_group (hc : ActualClock g P F h Y T) (hr : r ∈ T) (d : D) :
    chamber g r (g.target P F d) = place g r d := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hw⟩ := mem_biUnion.mp hx
    have h1 := g.overlay.lift_walk (g.real_walk.mpr (g.in_block.mp hy)) (hc.origin _ hr).2.2
    exact g.overlay.in_block.mpr (g.overlay.walk_trans (g.overlay.in_block.mp hw) h1)
  · intro hx
    exact mem_biUnion.mpr ⟨_,g.block_self _ _,hx⟩

def population (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (r : Era V E) (C : Finset V) (b : ℕ) :=
  univ.filter fun J => s ≤ age g P F T J ∧ band s l (age g P F T J) = b ∧ chamber g r J = C

def cohort (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (r : Era V E) (J : Finset V) :=
  population g P F T s l r (chamber g r J) (band s l (age g P F T J))

def roster (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (r : Era V E) (C : Finset V) :=
  population g P F T s l r C (band s l r.finish)

variable {l : Shift}
theorem in_cohort :
    J' ∈ cohort g P F T s l r J ↔
      s ≤ age g P F T J' ∧ band s l (age g P F T J') = band s l (age g P F T J) ∧
        chamber g r J'=chamber g r J := by simp [cohort,population]

theorem cohort_self (ha : s ≤ age g P F T J) (r : Era V E) (l : Shift) :
    J ∈ cohort g P F T s l r J := in_cohort.mpr ⟨ha,rfl,rfl⟩

theorem cohort_same (h : J' ∈ cohort g P F T s l r J) :
    cohort g P F T s l r J' = cohort g P F T s l r J := by
  obtain ⟨_,h1,h2⟩ := in_cohort.mp h
  rw [cohort,h1,h2]; rfl

theorem cohort_later (hm : r.cmp ⊆ q.cmp) :
    cohort g P F T s l r J ⊆ cohort g P F T s l q J := by
  intro J' h'
  obtain ⟨h1,h2,h3⟩ := in_cohort.mp h'
  exact in_cohort.mpr ⟨h1,h2,Subset.antisymm (chamber_mono hm h3.subset)
    (chamber_mono hm h3.symm.subset)⟩

def snapshots (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (J : Finset V) :=
  T.filter fun r => s ≤ age g P F T J ∧ (cohort g P F T s l r J).card ≤ limit

def zone (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (J : Finset V) :=
  insert J ((snapshots g P F T s l J).biUnion fun r => cohort g P F T s l r J)

theorem zone_self (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (J : Finset V) : J ∈ zone g P F T s l J := mem_insert_self _ _

theorem small_cohort (hj : s ≤ age g P F T J) (hr : r ∈ T) (hs : (cohort g P F T s l r J).card ≤ limit) :
    cohort g P F T s l r J ⊆ zone g P F T s l J :=
  fun _ h => mem_insert_of_mem (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,hj,hs⟩,h⟩)

end Era
end
end RSF

