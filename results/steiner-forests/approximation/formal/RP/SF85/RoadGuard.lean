import RP.SF85.GroveReturn
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

structure RunIn (F : Finset E) (X : Finset V) (K : Finset E) (a b : V) : Prop where
  walk : g.walk F a b
  path : K=g.path F a b
  same : g.SameUse F X K

def onRim (x a b : V) (t : ℚ) := g.within x a t ∨ g.within x b t

structure Guard (F : Finset E) (X : Finset V) (D₀ R : ℚ) : Prop where
  forest : g.forest F
  seen : g.coversEdges F X
  short : ∀ K a b,g.RunIn F X K a b → ∀ x ∈ g.vertices K,∀ y ∈ g.vertices K,
    ∀ t,g.within x y t → g.shortIn K x y (D₀*t)
  apart : ∀ K a b,g.RunIn F X K a b → ∀ C u v,g.RunIn F X C u v →
    Disjoint K C → ∀ x ∈ g.vertices K,∀ y ∈ g.vertices C,∀ t,t ≤ R →
      g.within x y t → g.onRim x a b (D₀*t) ∨ g.onRim y u v (D₀*t)

def Faces (F : Finset E) (X U : Finset V) (D₀ : ℚ) :=
  ∀ K a b,g.RunIn F X K a b → ∀ x ∈ g.vertices K,∀ y ∈ U,
    ∀ t,g.within x y t → g.onRim x a b (D₀*t)

variable {g}

namespace RunIn
variable (r : g.RunIn F X K a b)
include r

omit [Fintype V] [DecidableEq V] in
theorem sub : K ⊆ F := r.path ▸ g.path_sub F a b

omit [Fintype V] in
theorem halves (hf : g.forest F) (hx : x ∈ g.vertices K) :
    g.walk F x a ∧ g.walk F x b ∧ g.path F x a ⊆ K ∧ g.path F x b ⊆ K := by
  obtain ⟨i,hi,he⟩ := g.mem_vertices.mp hx
  obtain ⟨h1,h2,_⟩ := g.both_halves hf r.walk (g.end_on hf r.walk (r.path.subset hi) he)
  have h3 := g.reaches_edge r.walk (r.path.subset hi) he
  rw [g.path_symm F a x] at h1
  exact ⟨h3,g.walk_trans h3 r.walk,h1.trans r.path.symm.subset,h2.trans r.path.symm.subset⟩

omit [Fintype V] in
theorem along (hf : g.forest F) (hx : x ∈ g.vertices K) (hy : y ∈ g.vertices K) :
    g.walk K x y := by
  obtain ⟨hx,h₁⟩ := r.halves hf hx
  obtain ⟨hy,h₂⟩ := r.halves hf hy
  exact g.walk_trans (g.lift_walk (g.path_walk hf hx) h₁.2.1)
    (g.walk_symm (g.lift_walk (g.path_walk hf hy) h₂.2.1))

theorem exit_mark (hf : g.forest F) (hc : g.coversEdges F X)
    (hx : x ∈ g.vertices K) (hw : g.walk F x y) (hy : y ∈ X) :
    g.between F x a y ∨ g.between F x b y := by
  obtain ⟨i,hi,he⟩ := g.mem_vertices.mp hx
  exact g.exits_to_mark hf hc r.walk (r.path ▸ r.same) (r.path.subset hi) he hw hy

theorem exit_other (hf : g.forest F) (hc : g.coversEdges F X)
    (hx : x ∈ g.vertices K) (hw : g.walk F x y) (hy : y ∈ g.vertices C)
    (hs : C ⊆ F) (hd : Disjoint K C) :
    g.between F x a y ∨ g.between F x b y := by
  obtain ⟨i,hi,he⟩ := g.mem_vertices.mp hx
  obtain ⟨j,hj,hx⟩ := g.mem_vertices.mp hy
  exact g.exits_by_edge hf hc r.walk (r.path ▸ r.same) (r.path.subset hi) he hw
    (hs hj) hx (fun h => disjoint_right.mp hd hj (r.path.symm.subset h))
end RunIn

end
end R85.Net

