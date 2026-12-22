import RP.SF167.PortDivide
import RP.SF167.ShipPrint
namespace R67.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [QCode I] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m : Bucket.Dial} {n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}

open Bucket Net
variable {y₀ : I → ℚ} {j₀ : I → ℕ} {ls : List (Finset (Spec V I))}


def compute (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial) :
    ℕ → Finset I → Deck g a
  | 0,_ => start g a
  | n+1,S =>
    if S=∅ then start g a else
      let L := below m y₀ S
      add y₀ u m L (S \ L) (compute g a y₀ u m n L)

theorem compute_ok (g : Net V E D) (a : I → Pouch D) (u : I → ℚ)
    (hs : Scale m y₀ S j₀) (hα : α < shifts)
    (hh : ∀ i ∈ S, j₀ i % shifts ≠ α) (hn : S.card ≤ n) :
    Exact g a y₀ u m S (compute g a y₀ u m n S) := by
  induction n generalizing S with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [he];exact start_ok _ _ _ _ _
  | succ n ih =>
    rw [compute]
    split
    next h => rw [h];exact start_ok _ _ _ _ _
    next h =>
      have h1 := strict m hs.pos (nonempty_iff_ne_empty.mpr h)
      have h2 := ih (hs.sub h1.1) (fun v hv => hh v (h1.1 hv))
        (Nat.le_of_lt_succ ((card_lt_card h1).trans_le hn))
      have h3 := hs.sub (show S \ below m y₀ S ⊆ S from sdiff_subset)
      have h4 : Stride m y₀ (below m y₀ S) (S \ below m y₀ S) :=
        ⟨well_separated y₀ S,h3.pos,fun _ hy => cluster_bound h3 (indivisible hs.pos)
          hα (fun v hv => hh v (mem_sdiff.mp hv).1) hy⟩
      have h5 := h2.append h4 (sdiff_nonempty.mpr h1.2)
      rwa [union_sdiff_of_subset h1.1] at h5

def decks (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I) :=
  let j := labels m y₀ S.card S
  Net.Band.Desk.memo (univ : Finset (key S)).serial (start g a) fun e =>
    let U := names y₀ S j e
    compute g a y₀ u m U.card U

theorem decks_ok (g : Net V E D) (a : I → Pouch D) (u : I → ℚ)
    (m : Dial) (hy : ∀ i ∈ S, 0 < y₀ i) (e : key S) :
    Exact g a y₀ u m (names y₀ S (labels m y₀ S.card S) e) (decks g a y₀ u m S e) := by
  have hj := (labels_ok m hy le_rfl).1
  have hs : names y₀ S (labels m y₀ S.card S) e ⊆ S := filter_subset _ _
  unfold decks
  rw [Net.Band.Desk.memo_at _ _ (mem_serial.mpr (mem_univ _))]
  exact compute_ok g a u (hj.sub hs) e.2.isLt (fun _ h => (mem_filter.mp h).2.2) le_rfl

end
end R67.Parcel.Dispatch
