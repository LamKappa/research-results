import RP.SF165.Public.Meters
import RP.SF167.Occupied
namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}
variable {T : Finset (Era V E)} {r q : Era V E} {Y : ℚ}
    {Z L K : Finset (TrialID V E)} {a : TrialID V E} {W J : Finset V}

variable [Fintype D]
open Stop


def heldAt (r : Era V E) (J : Finset V) := (r.names ∩ J).card
variable {b : Crown V}

namespace Scene
variable (c : Scene g P F h S p ρ Y T K)
include c

theorem in_row (hr : r ∈ T) (hU : U ∈ g.parts (P ∪ F)) (hx : x ∈ U) (he : x ∈ r.names) :
    g.block r.old x ∈ Era.traffic g P F r U := by
  obtain ⟨d,hd,hw⟩ := pending ((c.clock.sound _ hr).1.valid _ he)
  refine Era.owner_row.mpr ⟨d,(component c.served hd).symm.trans
    ((g.eq_of_in_part hU _).mp hx).symm,hw,?_⟩
  rcases hd with rfl|rfl
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_singleton_self _)

theorem owned_count (hr : r ∈ T) (hU : U ∈ g.parts (P ∪ F)) :
    heldAt r U ≤ Era.count g P F r U := by
  have hi : g.independent r.old (r.names ∩ U) := fun _ hx _ hy hw =>
    (c.clock.sound _ hr).1.sep _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 hw
  rw [heldAt,← g.independent_card hi]
  apply card_le_card
  intro B hB
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
  exact c.in_row hr hU (mem_inter.mp hx).2 (mem_inter.mp hx).1

omit c [Fintype V] [DecidableEq E] in
theorem remaining (r : Era V E) (hx : x ∈ U) :
    heldAt r U = heldAt r (U.erase x) + (if x ∈ r.names then 1 else 0) := by
  have he : r.names ∩ U.erase x = (r.names ∩ U).erase x := by
    ext
    simp only [mem_inter,mem_erase]
    tauto
  unfold heldAt
  rw [he]
  by_cases ht : x ∈ r.names
  · rw [ite_eq_left ht,card_erase_add_one (mem_inter.mpr ⟨ht,hx⟩)]
  · rw [ite_eq_right ht,erase_eq_of_notMem (fun h => ht (mem_inter.mp h).1),add_zero]

theorem top_live (hr : r ∈ T) :
    1 ≤ heldAt r U ↔ 2*r.start < peak p U := by
  exact card_pos.trans (c.atPeak hr)

theorem next_live (hr : r ∈ T) (hb : Hold S p (rank g ρ) U b) :
    2 ≤ heldAt r U ↔ 2*r.start < b.b p U := by
  rw [remaining r hb.head.1,Crown.b,← c.top_live hr]
  by_cases he : b.v ∈ r.names
  · rw [ite_eq_left he]; omega
  have hx : heldAt r (U.erase b.v) = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hn,hm⟩ := mem_inter.mp hx
    exact he (c.on_high hr hb.head.2 (mem_erase.mp hm).2 hn)
  rw [hx,ite_eq_right he]
  omega

theorem third_live (hr : r ∈ T) (hb : Hold S p (rank g ρ) U b) :
    3 ≤ heldAt r U ↔ 2*r.start < b.c p U := by
  by_cases hu : 0 < peak p U
  · obtain ⟨hj,hj',_⟩ := hb.active hu
    have hv : p b.j = peak p (U.erase b.v) := hj'
    rw [remaining r hb.head.1,remaining r hj,Crown.c,← c.top_live hr]
    by_cases he : 1 ≤ heldAt r ((U.erase b.v).erase b.j)
    · obtain ⟨x,hx⟩ := card_pos.mp he
      obtain ⟨hn,hx'⟩ := mem_inter.mp hx
      have hm := (mem_erase.mp hx').2
      rw [ite_eq_left (c.on_high hr hv hm hn),
        ite_eq_left (c.on_high hr hb.head.2 (mem_erase.mp hm).2 hn)]
      omega
    · split_ifs <;> omega
  have hn := (c.clock.origin _ hr).1
  have hx : heldAt r U = 0 := by
    by_contra! he
    exact hu (lt_of_le_of_lt (by linarith) ((c.top_live hr).mp (Nat.pos_of_ne_zero he)))
  have he : b.c p U ≤ peak p U := peak_le (peak_nn _ _)
    (fun _ hh => le_peak _ (mem_erase.mp (mem_erase.mp hh).2).2)
  rw [hx]
  constructor <;> intro h <;> linarith

end Scene
end
end R65.Public
