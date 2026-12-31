import RP.SF167.Travel
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}


variable [Fintype V]

theorem Simple.deploy (hp : ∀ v, 0 ≤ p v) (hb : peak p L ≤ b)
    (h : Simple g N (d.arc b) x y S a) (hw : Packed g N p L w X c) (hx : x ∈ X) :
    Hit g N p ∨ Packed g N p L w (insert y X) (c+a) := by
  induction h generalizing X c with
  | stay x => rw [insert_eq_of_mem hx,add_zero]; exact .inr hw
  | @leg x z y S a h1 _ _ ih =>
    rcases hw.extend hp ((peak_nn p _).trans hb) (fun _ hv => (le_peak _ hv).trans hb) hx
      (d.has _ _ h1) with hit|he
    · exact .inl hit
    rcases ih he (mem_insert_self _ _) with hit|hh
    · exact .inl hit
    rw [← add_assoc]
    exact .inr (hh.sub (insert_subset_insert _ (subset_insert _ _)))

theorem route_delivery (hp : ∀ v, 0 ≤ p v) (hb : peak p L ≤ b)
    (h : g.walk N x y) (d : Table g N p L) :
    Hit g N p ∨ Packed g N p L x {x,y} (routeCost g N (d.arc b) x y) := by
  have h0 := fun u v (hw : g.walk N u v) => d.nonneg hb hw
  have ht := (route_spec h0).real x y h
  obtain ⟨S,a,ha,hs⟩ := ht.prepend h0 (Simple.stay y)
  rcases hs.deploy hp hb (Packed.self _ _ _ _ _) (mem_singleton_self _) with hit|he
  · exact .inl hit
  · rw [zero_add,pair_comm] at he
    rw [add_zero] at ha
    exact .inr (he.bump ha)

def Table.closedCost (d : Table g N p L) (x y : V) :=
  min (d.toll x y) (routeCost g N (d.arc (peak p L)) x y)

theorem finish_band (hp : ∀ v, 0 ≤ p v) (d : Table g N p L) :
    Hit g N p ∨ ∃ a : Table g N p L, a.toll = d.closedCost := by
  apply checkTable hp
  intro x y hw
  unfold Table.closedCost
  rcases le_total (d.toll x y) (routeCost g N (d.arc (peak p L)) x y) with h|h
  · rw [min_eq_left h]
    exact .inr (d.has _ _ hw)
  · rw [min_eq_right h]
    exact route_delivery hp le_rfl hw d

end Band
end
end R67.Net
