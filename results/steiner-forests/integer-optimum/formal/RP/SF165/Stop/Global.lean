import RP.SF165.Stop.VacancyBill

/-! Integration of the common comparison mesh. All charges, including
the loss of simultaneous winners, belong to this same comparison. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

variable [QCode V] (h : Field g N F K p rank a t o w m)
include h

theorem combined (hs : Shelter g F K p a) :
    (∑ U ∈ g.parts F, (sheet g F K p a w m U).vacancyTime (preference g F p a)) +
    (∑ U ∈ g.parts F, ∑ v ∈ (sheet g F K p a w m U).support,
      (sheet g F K p a w m U).credit (preference g F p a) v) + o.G ≤
      (∑ v ∈ live univ p, credit g F K p a w m (preference g F p a) v) +
      o.S1 + o.Ea/2 + o.H2 + o.H3 := by
  have hb := Mesh.area_mono (g:=m) fun n _ => pointwise h hs n
  simp only [Mesh.area_add] at hb
  have hf : (preference g F p a).ordered p univ := Cut.Preference.by_prize_valid _ _ _
  rw [total_vacancy,total_local h,historical h,← credit_sum hf,fixed _ _ h.nn h.heights,
    show g.rent F p = o.S1 from h.first] at hb
  linarith only [hb,owner_time h,portal_time h]


end Layer

end
end R65.Stop
