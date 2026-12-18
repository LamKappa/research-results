import RP.SF85.ConnectBand
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable [Fintype E] {ι : Type} {Z Z₁ Z₂ : Finset ι}
   {r s vₜ : ι → V} {y₀ m : ι → ℚ} {D₀ D₁ R δ α β : ℚ} {i₀ j₀ : ι}

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}


abbrev Rack (V E : Type) := ℚ → Patch V E

def raw (root : Finset E) (levels : Finset ℚ) (q : Rack V E) :=
  root ∪ levels.biUnion fun i => (q i).body

def postsAt (X₀ : Finset V) (levels : Finset ℚ) (q : Rack V E) :=
  X₀ ∪ levels.biUnion fun i => (q i).marks

def aboveAt (levels : Finset ℚ) (c : ℚ) := levels.filter fun t => c < t
def atLeast (levels : Finset ℚ) (c : ℚ) := levels.filter fun t => c ≤ t

def stageSites (root : Finset E) (X₀ : Finset V) (levels : Finset ℚ) (q : Rack V E) :=
  g.sites (raw root levels q) X₀

def highSites (root : Finset E) (X₀ : Finset V) (levels : Finset ℚ) (q : Rack V E) (t : ℚ) :=
  g.stageSites root X₀ (aboveAt levels t) q

def patchIn (q : Rack V E) (t : ℚ) (k : Patch V E) : Rack V E :=
  fun u => if u=t then (q t).join k else q u

variable {q : Rack V E} {z₀ : Patch V E} {L₁ L₂ : Finset ℚ}
variable {g}

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem mem_raw : e ∈ raw root levels q ↔ e ∈ root ∨ ∃ t ∈ levels,e ∈ (q t).body := by
  simp only [raw,mem_union,mem_biUnion]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem raw_mono {q : Rack V E} (h : L₁ ⊆ L₂) :
    raw root L₁ q ⊆ raw root L₂ q := union_subset_union (Subset.refl _) (biUnion_subset_biUnion_of_subset_left _ h)

omit [Fintype V] [Fintype E] in
theorem stage_mono (h : L₁ ⊆ L₂) :
    g.stageSites root X₀ L₁ q ⊆ g.stageSites root X₀ L₂ q :=
  union_subset_union (g.vertices_mono (raw_mono h)) (Subset.refl _)

omit [Fintype V] [Fintype E] in
@[simp] theorem patch_here (q : Rack V E) (t : ℚ) (z₀ : Patch V E) :
    patchIn q t z₀ t = (q t).join z₀ := ite_eq_left rfl

omit [Fintype V] [Fintype E] in
theorem patch_else (q : Rack V E) (h : c ≠ t) (z₀ : Patch V E) :
    patchIn q t z₀ c = q c := ite_eq_right h

omit [Fintype V] [Fintype E] in
theorem patch_raw {q : Rack V E} (ht : t ∈ levels) :
    raw root levels (patchIn q t z₀) = raw root levels q ∪ z₀.body := by
  ext e
  rw [mem_raw,mem_union,mem_raw]
  constructor
  · rintro (he|⟨u,hu,he⟩)
    · exact .inl (.inl he)
    by_cases he' : u=t
    · subst u
      rw [patch_here] at he
      exact (mem_union.mp he).imp_left fun h => .inr ⟨_,ht,h⟩
    rw [patch_else _ he'] at he
    exact .inl (.inr ⟨_,hu,he⟩)
  rintro ((he|⟨u,hu,he⟩)|he)
  · exact .inl he
  · exact .inr ⟨u,hu,by
      by_cases h : u=t
      · subst u;rw [patch_here]; exact mem_union_left _ he
      rw [patch_else _ h];exact he⟩
  exact .inr ⟨_,ht,by rw [patch_here];exact mem_union_right _ he⟩

omit [Fintype V] [Fintype E] in
theorem patch_posts {q : Rack V E} (ht : t ∈ levels) :
    postsAt X₀ levels (patchIn q t z₀) = postsAt X₀ levels q ∪ z₀.marks := by
  ext e
  simp only [postsAt,mem_union,mem_biUnion]
  constructor
  · rintro (he|⟨u,hu,he⟩)
    · exact .inl (.inl he)
    by_cases he' : u=t
    · subst u
      rw [patch_here] at he
      exact (mem_union.mp he).imp_left fun h => .inr ⟨_,ht,h⟩
    rw [patch_else _ he'] at he
    exact .inl (.inr ⟨_,hu,he⟩)
  rintro ((he|⟨u,hu,he⟩)|he)
  · exact .inl he
  · exact .inr ⟨u,hu,by
      by_cases h : u=t
      · subst u;rw [patch_here]; exact mem_union_left _ he
      rw [patch_else _ h];exact he⟩
  exact .inr ⟨_,ht,by rw [patch_here];exact mem_union_right _ he⟩

omit [Fintype V] [Fintype E] in
theorem raw_away {q : Rack V E} (ht : t ∉ levels) :
    raw root levels (patchIn q t z₀)=raw root levels q := by
  exact congrArg (root ∪ ·) (biUnion_congr rfl fun i h => by
    rw [patch_else _ (show i≠t from fun hh => ht (hh ▸ h))])

omit [Fintype V] [Fintype E] in
theorem posts_away {q : Rack V E} (ht : t ∉ levels) :
    postsAt X₀ levels (patchIn q t z₀)=postsAt X₀ levels q := by
  exact congrArg (X₀ ∪ ·) (biUnion_congr rfl fun i h => by
    rw [patch_else _ (show i≠t from fun hh => ht (hh ▸ h))])

end
end R85.Net

