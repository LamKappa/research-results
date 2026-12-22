import RP.SF167.TrackLevel
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [QCode V] [QCode E] [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

open R67.Split ForestDP Band.Desk
namespace Track
variable {b' : V → ℚ} {t Y : ℚ} {N : Finset E}

variable {h : History E}

def representatives (P : Finset E) (B : Finset V) :=
  Calc.greedy (g.block P) (univ.filter (g.pending P)).serial B

omit [QCode E] in
theorem extend (hv : ∀ v ∈ B, g.pending P v) (hb : g.independent P B) :
    g.Leaders P (representatives g P B) ∧ B ⊆ representatives g P B := by
  let X := univ.filter (g.pending P)
  have hh : B ⊆ X := fun _ h => mem_filter.mpr ⟨mem_univ _,hv _ h⟩
  have h := Calc.greedy_ok (g.block P) X.serial (B:=B)
    (fun _ h1 _ h2 he => hb _ h1 _ h2 (g.block_eq.mp he))
  rw [serial_toFinset,union_eq_left.mpr hh] at h
  refine ⟨⟨fun _ hv => (mem_filter.mp (h.1 hv)).2,
    fun _ h1 _ h2 hw => h.2.2.1 h1 h2 (g.block_eq.mpr hw),?_⟩,h.2.1⟩
  intro v hp
  obtain ⟨x,hx,he⟩ := h.2.2.2 v (mem_serial.mpr (mem_filter.mpr ⟨mem_univ _,hp⟩))
  exact ⟨x,hx,g.block_eq.mp he.symm⟩

def read : History E → Finset E → (Finset V × (V → ℚ))
  | .done,_ => (∅,fun _ => 0)
  | .tick i t h,P =>
    let a := read h (insert i P)
    let S := representatives g P a.1
    (S,payNow t S a.2)

omit [QCode E] in
theorem read_ok (ha : g.Progress P w h) : g.Roster P h (read g h P).1 (read g h P).2 := by
  induction ha with
  | done h => exact .done h
  | @tick P w i t h _ _ ht _ _ _ ih =>
    have hh := g.first_leaders ih
    have hv : ∀ v ∈ (read g h (insert i P)).1, g.pending P v :=
      fun _ h => g.pending_down (subset_insert i P) (hh.valid _ h)
    have hs : g.independent P (read g h (insert i P)).1 := fun _ h1 _ h2 hw =>
      hh.sep _ h1 _ h2 (g.lift_walk hw (subset_insert i P))
    obtain ⟨hS,hsub⟩ := extend g hv hs
    exact .tick ht hS hsub ih
end Track
end
end R67.Net
