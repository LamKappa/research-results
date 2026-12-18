import RP.SF85.ShipOutput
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



theorem low (i : Option (key S)) (hw : g.walk univ pv.1 pv.2) :
    amount g a y₀ u m S pv ≤ listPrice pv (each g a y₀ u m S i) := by
  rw [amount,ite_eq_left ((Net.Band.Desk.can_test _ _ _ _).mpr hw)]
  exact (ForestDP.minimum (fun k => listPrice pv (each g a y₀ u m S k)) univ.serial none).2.2 i
    (mem_serial.mpr (mem_univ _))

theorem amount_nn (hy : ∀ i ∈ S,0 < y₀ i) (hc : Clean g a y₀ u m S) :
    ∀ e,0 ≤ amount g a y₀ u m S e := by
  intro e
  rw [amount]
  split
  next h =>
    have ht := (each_ok hy hc (preferred g a y₀ u m S e)).desk
    exact add_nonneg (ht.nonneg _ _ ((Net.Band.Desk.can_test _ _ _ _).mp h))
      (mul_nonneg (by norm_num) ht.fee)
  exact le_rfl

theorem cheapest_table (hy : ∀ i ∈ S,0 < y₀ i) (hc : Clean g a y₀ u m S)
    (hu : ∀ i ∈ S,u i ≤ y₀ i)
    (hm : ∀ i ∈ S,∀ x z : Net.Arm,g.within (g.endsAt a (i,x)) (g.endsAt a (i,z)) (m.lamp.M*y₀ i)) :
    g.Folded a y₀ u S (amount g a y₀ u m S) m.lamp (frac m) := by
  apply from_print (label:=labels m y₀ S.card S) hy hu hm
  · intro v hv
    simpa [listPrice,each] using low (a:=a) (y₀:=y₀) (u:=u) (m:=m) (S:=S) none hv
  intro e
  have h := (decks_ok g a u m hy e).clean (hc _)
  exact ⟨_,h.1,fun _ hv => low (some e) hv⟩

theorem deal (hy : ∀ i ∈ S, 0 < y₀ i)
    {e : key S} (he : alertIndex g a y₀ u m S=some e) :
    ∃ d, (decks g a y₀ u m S e).first=some d ∧
      d.names ⊆ S ∧ (∀ i ∈ d.names,Known g a d.items i) ∧
      p*g.bill d.items < ∑ i ∈ d.names,u i := by
  obtain ⟨d,h₁,h₂⟩ := flagged hy he
  exact ⟨d,h₁,h₂.2.1.1.trans (filter_subset _ _),h₂.2.1.2.1,h₂.2.1.profit⟩

end
end R85.Parcel.Dispatch

