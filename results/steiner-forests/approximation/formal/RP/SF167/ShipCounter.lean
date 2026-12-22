import RP.SF167.RouteTable
import RP.SF167.ChoiceSize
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


/-- The per-rank allowance grows additively. Across disjoint layers
the coefficient is bounded by three times the leg budget per name. -/
def overhead (m : Dial) (L : Finset I) := lengthBound m * (3*L.card)

omit [DecidableEq I] in
omit [QCode I] in
theorem overhead_mono (m : Dial) (h : L ⊆ S) : overhead m L ≤ overhead m S :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card h))

omit [QCode I] in
theorem overhead_add (hs : Disjoint L S) (hn : S.Nonempty) (m : Dial) :
    overhead m L + lengthBound m * (2*S.card+1) ≤ overhead m (L ∪ S) := by
  unfold overhead
  rw [← Nat.left_distrib,card_union_of_disjoint hs]
  have hh := card_pos.mpr hn
  exact Nat.mul_le_mul_left _ (by omega)

omit [QCode V] [QCode I] in
theorem Delivers.allow (hd : Delivers g a L u h q κ rt)
    (hs : L ⊆ S) (hc : κ ≤ β) : Delivers g a S u h q β rt := by
  have ha : Desk g a u S h q := by
    refine ⟨hd.desk.fee,hd.desk.nonneg,?_⟩
    intro H x y hxy P hx
    obtain ⟨ha,he,_⟩ := hd.use _ _ hxy H P hx
    exact ⟨_,ha.allow hs,he⟩
  refine ⟨ha,?_⟩
  intro x y hxy H P hx
  obtain ⟨h1,h2,h3⟩ := hd.use _ _ hxy H P hx
  exact ⟨h1.allow hs,h2,(h3.up h1 hc).allow hs le_rfl⟩

def radius (m : Dial) (y₀ : I → ℚ) (S : Finset I) := m.lamp.radius*peak y₀ S

def routeUp (L S : Finset I) (q : V → V → ℚ) (y₀ u : I → ℚ) (m : Dial)
    (rt : Router g a) : Router g a :=
  higher S q u (allowanceRate y₀) (top m y₀ L) (radius m y₀ S) (space m) (lengthBound m)
    (window m) (2*S.card+1) rt

def nextQuote (g : Net V E D) (a : I → Pouch D) (L S : Finset I)
    (q : V → V → ℚ) (y₀ u : I → ℚ) (m : Dial) :=
  let d := device (primitive g a y₀ m L S q) u (allowanceRate y₀)
  let paths := result d (window m) (2*S.card+1)
  Net.Band.Desk.square univ.serial 0 fun x y => d.fee (paths x y)

theorem nextQuote_eq (g : Net V E D) (a : I → Pouch D) (q : V → V → ℚ) (u : I → ℚ)
    (h : Stride m y₀ L S) (hn : S.Nonempty) :
    nextQuote g a L S q y₀ u m = (layer h hn).cost g a q u := by
  unfold nextQuote
  rw [Net.Band.Desk.square_eq (by simp)]
  funext x y
  exact table_equals _ _ _ _ _

theorem up_ok (hd : Delivers g a L u (top m y₀ L) q (overhead m L) rt)
    (hs : Stride m y₀ L S) (hn : S.Nonempty)
    (ht : ∀ j ∈ primitive g a y₀ m L S q, ¬negative u j) :
    Delivers g a (L ∪ S) u (top m y₀ (L ∪ S)) (nextQuote g a L S q y₀ u m)
      (overhead m (L ∪ S)) (routeUp L S q y₀ u m rt) := by
  let z := layer hs hn
  have hb := higher_ok hd hs.dist.1 z.nonnegative z.gap z.base z.full z.distance z.positive
    (Nat.succ_pos (2*S.card)) ht
  have he : top m y₀ (L ∪ S) = 4*z.radius := by
    rw [hs.top_eq hn]; rfl
  rw [he,nextQuote_eq g a q u hs hn]
  exact hb.allow (Subset.refl _) (overhead_add hs.dist.1 hn m)
end
end R67.Parcel.Dispatch
