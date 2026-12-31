import DD.Time.Access
/-! Subadditive size control for every iterate. The length measure
counts normalized signed numerators and positive denominators. There is
no rational-unit-cost rule, and no feasibility assumption is used. -/
namespace DD.Time
open KSum KSum.BT KSum.BT.BitSizes Finset

theorem lookupSize {I : Type} [Fintype I] [Enc I] (x : I → ℚ) (i : I) :
    mass (x i) ≤ size x := by
  have v := size_mem (mem_entries.mpr (rfl : x i = x i))
  change _ ≤ size (entries x)
  rw [size_pair] at v
  exact (mass_le_size _).trans ((Nat.le_add_left ..).trans v)

theorem rowSize {I : Type} [Fintype I] [Enc I] {r : (I → ℚ) × ℚ}
    {L : List ((I → ℚ) × ℚ)} (h : r ∈ L) (i : I) :
    mass (r.1 i) ≤ size L := by
  have v := size_mem h
  have e : size r.1 ≤ size r := by cases r;simp only [size_pair];omega
  exact (lookupSize r.1 i).trans (e.trans v)

theorem increment (x a d : ℚ) :
    mass (max 0 (x+d*a)) ≤ mass x + size d + mass a + 4 := by
  rcases max_choice 0 (x+d*a) with m|m
  · rw [m,mass_zero];omega
  rw [m]
  have g := mass_add x (d*a)
  have p := mass_mul d a
  have f := mass_le_size d
  omega

theorem vectorBounds {Γ : Scope} {I : Γ.I → Type} [∀ i, Fintype (I i)] [∀ i, Enc (I i)]
    {n u v : Γ.I → ℕ} (all : Universe Γ I) (sn : Small Γ n)
    (su : Small Γ u) (sv : Small Γ v) (z : ∀ i, ℕ → I i → ℚ)
    (bound : ∀ i k j, mass (z i k j) ≤ u i + k*v i) :
    Fast.IterBound Γ n z := by
  let M := fun i => 2*(u i + n i * v i)+1
  have p : Small Γ M := ((Poly.const 2).mul (su.add (sn.mul sv))).plus 1
  have dom := all.space
  refine ⟨_,(dom.mul ((Poly.const 2).add (((Poly.const 2).add dom).add p))).plus 2,?_⟩
  intro i k hk
  apply size_function
  intro j
  have t := (bound i k j).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
  exact (size_le_mass _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 t) _)
end DD.Time
