import RP.SF167.TicketRun
namespace R67.Parcel
open Finset
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S S' L B : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D}

noncomputable section
variable {n : ℕ} {v u : Mask D → ℚ} {r : Mask D → Bool}
variable [Fintype E] [QCode V] [QCode D]
    {q₀ : Probe D} {z : Stock E D} {C : Bucket.Dial} {K : Finset (Mask D)}
    {h₀ : ℕ} {y₀ : Mask D → ℚ} {W : Finset (V × V)} {pr : V × V → ℚ}
open Dispatch


def evaluateAll (g : Net V E D) (f : Mask D → Pouch D) (y₀ : Mask D → ℚ) (C : Bucket.Dial)
    (h₀ n : ℕ) : Program E D :=
  fun u q₀ => (bounded q₀.pool h₀).serial.findSome? (perRow g f y₀ u C n q₀)

def checked (g : Net V E D) (f : Mask D → Pouch D) (y₀ : Mask D → ℚ)
    (C : Bucket.Dial) : Rules V D :=
  fun u L pr => g.Folded f y₀ u L pr C.lamp (Bucket.frac C)

theorem all_given (hd : Disjoint q₀.base q₀.pool) (hy : ∀ i ∈ q₀.pool,0 < y₀ i)
    (he : evaluateAll g f y₀ C h₀ n u q₀=some z) : Gainful g f u q₀ z := by
  obtain ⟨K,hk,h⟩ := List.exists_of_findSome?_eq_some he
  exact good_row (bounded_iff.mp (mem_serial.mp hk)).1 hd hy h

theorem clear (hy : ∀ i ∈ q₀.pool,0 < y₀ i)
    (hu : ∀ i ∈ q₀.pool,u i ≤ y₀ i)
    (hm : ∀ i ∈ q₀.pool,∀ x z : Net.Arm,g.within (g.endsAt f (i,x)) (g.endsAt f (i,z)) (C.lamp.M*y₀ i))
    (he : evaluateAll g f y₀ C h₀ n u q₀=none) :
    Certified g f u (checked g f y₀ C) q₀ h₀ n := by
  intro K hs hK
  have h := List.findSome?_eq_none_iff.mp he K (mem_serial.mpr (bounded_iff.mpr ⟨hs,hK⟩))
  have hp (i) (hi : i ∈ q₀.pool \ K) := hy _ (mem_sdiff.mp hi).1
  rw [perRow] at h
  split at h
  next e hv =>
    obtain ⟨d,hd,_⟩ := deal hp hv
    rw [hd,Option.map_some] at h
    contradiction
  next hv =>
    have hc := unflagged.mp hv
    exact ⟨_,amount_nn hp hc,cheapest_table hp hc (fun _ hi => hu _ (mem_sdiff.mp hi).1)
      (fun _ hi => hm _ (mem_sdiff.mp hi).1),rejects (Option.map_eq_none_iff.mp h)⟩

end
end R67.Parcel
