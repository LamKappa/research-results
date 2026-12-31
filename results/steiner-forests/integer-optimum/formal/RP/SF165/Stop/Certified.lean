import RP.SF165.Stop.Account
import RP.SF165.Stop.EntryValid

/-! The complete table, with the actual per-owner prices and winner
credits, is certified for a clock whose initial state has all prizes. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}



variable [QCode V] {Y₀ : Type} {A₀ : Flow V Y₀} {v₀ : V}


namespace Field
variable (h : Field g N F K p rank a t o w m)
include h

variable [Fintype E]

omit h [QCode V] [Fintype E] in
theorem support_sum (g : Net V E D) (F : Finset E) (p f : V → ℚ) :
    (∑ U ∈ g.parts F, ∑ v ∈ live U p, f v) =
      ∑ v ∈ live univ p, f v := by
  rw [← g.sum_parts F (live univ p) f]
  exact sum_congr rfl fun U _ => by rw [support_eq p U]

theorem leftovers :
    (∑ U ∈ g.parts F, (row g N F K p a w m A₀ v₀ U).H p) =
    o.H (∑ v ∈ live univ p, p v) := by
  rw [sum_congr rfl (fun U hu => h.tail_mass (U:=U) (A₀:=A₀) (v₀:=v₀) hu),sum_sub_distrib,sum_sub_distrib,
    support_sum,h.first,h.second,Exposure.H,Exposure.S2]
  ring

theorem face_value :
    (∑ U ∈ g.parts F, (row g N F K p a w m A₀ v₀ U).cut.amount) =
    (∑ v ∈ live univ p, p v) - (t + o.S1 - (register g N F K p a w m A₀ v₀).L) := by
  rw [sum_congr rfl (fun U hu => h.offer_mass (U:=U) (A₀:=A₀) (v₀:=v₀) hu),sum_sub_distrib,sum_sub_distrib,
    support_sum,h.original_bill]
  rfl

theorem certified (hs : Shelter g F K p a) (hv : v₀ ∈ live univ p)
    {y₀ : Y₀} (hi : live univ p ⊆ A₀.fresh y₀) :
    (register g N F K p a w m A₀ v₀).Valid A₀ y₀ (∑ v ∈ live univ p, p v) t o := by
  refine ⟨hi,rfl,⟨_,Body.universal g N (preference g F p a) h.nn A₀,
    fun _ hu => h.row_valid hu hv A₀⟩,h.original_bill,h.leftovers,?_,h.two,
    h.face_value,h.same_charge hs A₀ v₀⟩
  change (∑ U ∈ g.parts F, (peak p U - (a U).b p U)) = _
  rw [sum_sub_distrib,h.first,h.second,Exposure.S2,sub_sub_cancel]

end Field

end
end R65.Stop
