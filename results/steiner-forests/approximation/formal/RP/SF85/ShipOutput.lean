import RP.SF85.ShipOrder
namespace R85.Parcel.Dispatch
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

variable {Z₀ : Finset (V × V)} {pv : V × V} {pr tax₁ : V × V → ℚ}
    {fn : V × V → Action g a}


def carry (tax₁ : V × V → ℚ) (fn : V × V → Action g a) (Z : Finset (V × V)) :=
  loadOut (visit tax₁ fn Z.card Z ∅ (beginAt g a ∅)).2

def priceBudget (m : Dial) (k s : ℕ) := k * (1+lengthBound m*(3*s)) + lengthBound m*(3*s)*s

def loads (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I)
    (Z : Finset (V × V)) :=
  carry (weight g a y₀ u m S) (sendBy g a y₀ u m S) Z

omit [QCode I] in
theorem carry_ok (d : Driver g a L u κ pr tax₁ fn) (hj : Supplied g univ Z₀) :
    let e := carry tax₁ fn Z₀
    e.names ⊆ L ∧ Supplied g e.items Z₀ ∧ (∀ i ∈ e.names, Known g a e.items i) ∧
      p*g.bill e.items - ∑ i ∈ e.names, u i ≤ ∑ v ∈ Z₀, pr v ∧
      e.ticks ≤ Z₀.card*(1+κ)+κ*L.card := by
  have hh := visit_ok d hj (peak_nn tax₁ Z₀) (fun _ hi => le_peak _ hi)
    (P:=beginAt g a ∅) (empty_subset _) le_rfl
  let r := visit tax₁ fn Z₀.card Z₀ ∅ (beginAt g a ∅)
  refine ⟨hh.wins,hh.provided,r.2.out.serve,?_,?_⟩
  · have he : debit u (beginAt g a ∅)=0 := by simp [debit,beginAt]
    have hz : groups (beginAt g a ∅)=0 := by simp [groups,beginAt,spread]
    have ha := hh.price
    rw [he,hz,Nat.cast_zero,mul_zero,zero_add,add_zero] at ha
    exact ha
  · have h0 : potential (beginAt g a ∅) L=L.card := by simp [potential,beginAt,groups,spread]
    have h1 := hh.counter
    rw [h0] at h1
    exact (Nat.le_add_right _ _).trans h1

theorem dispatch_ok (hy : ∀ i ∈ S, 0 < y₀ i) (hc : Clean g a y₀ u m S)
    (hj : Supplied g univ Z₀) :
    let e := loads g a y₀ u m S Z₀
    e.names ⊆ S ∧ Supplied g e.items Z₀ ∧ (∀ i ∈ e.names, Known g a e.items i) ∧
      p*g.bill e.items - ∑ i ∈ e.names, u i ≤
        ∑ v ∈ Z₀, amount g a y₀ u m S v ∧
      e.ticks ≤ priceBudget m Z₀.card S.card := by
  exact carry_ok (driver hy hc) hj

def alertIndex (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I) :=
  let w := decks g a y₀ u m S
  ((univ : Finset (key S)).filter (fun e => (w e).first.isSome)).serial.head?

theorem unflagged :
    alertIndex g a y₀ u m S=none ↔ Clean g a y₀ u m S := by
  rw [alertIndex,List.head?_eq_none_iff,serial_eq_nil,eq_empty_iff_forall_notMem,Clean]
  simp

theorem flagged (hy : ∀ i ∈ S, 0 < y₀ i) {e : key S}
    (he : alertIndex g a y₀ u m S=some e) :
    ∃ d, (decks g a y₀ u m S e).first=some d ∧
      AlertOK g a u (names y₀ S (labels m y₀ S.card S) e) m (decks g a y₀ u m S e).boards d := by
  unfold alertIndex at he
  have hh := List.mem_of_mem_head? (a:=e) (l:=((univ : Finset (key S)).filter
    (fun i => (decks g a y₀ u m S i).first.isSome)).serial) (by simp [he])
  have h0 := (mem_filter.mp (mem_serial.mp hh)).2
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h0
  exact ⟨r,hr,(decks_ok g a u m hy e).trigger r hr⟩
end
end R85.Parcel.Dispatch

