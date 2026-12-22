import RP.SF167.SmallForm
/-! Use one denominator per node. The upper bound need not be divisible by any of them. -/
namespace R67.Matrix
variable {X Y I : Type} {d n : ℕ} {B : ℚ} {rows : Rows X}

def Rowwise (n : ℕ) (B : ℚ) (rows : Rows X) :=
  ∀ l ∈ rows,∃ d : ℕ,0 < d ∧ d ≤ n ∧ Small d B l.left ∧ Small d B l.right

theorem SlimRows.each_grid (h : SlimRows d B rows) (hd : 0 < d) (hn : d ≤ n) :
    Rowwise n B rows := fun l hl => ⟨_,hd,hn,h l hl⟩

theorem Rowwise.append {l r : Rows X} (hl : Rowwise n B l) (hr : Rowwise n B r) :
    Rowwise n B (l++r) :=
  fun _ ht => (List.mem_append.mp ht).elim (hl _) (hr _)

theorem Rowwise.block [QCode I] {A : Finset I} {G : I → Rows X}
    (hh : ∀ i,Rowwise n B (G i)) : Rowwise n B (each A G) := by
  intro t ht
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  exact hh i _ hi

theorem Rowwise.rename (hh : Rowwise n B rows) (τ : X → Y) :
    Rowwise n B (renamed τ rows) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨d,h₁,h₂,h₃,h₄⟩ := hh u hu
  exact ⟨d,h₁,h₂,h₃.rename τ,h₄.rename τ⟩

end R67.Matrix
