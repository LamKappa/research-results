import RP.SF165.Stop.Deal
import RP.SF165.Stop.Spend

/-! The branch with a discount binds each grantor to a real path in
the purchased trial graph. The mixed price vector remains fixed while
the different owners are inserted. -/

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

variable {M : Finset V} {y₀ : Y₀} {z : Shop V}

namespace Field

variable (h : Field g N F K z.prize z.priority a t o w m)
include h
variable [Fintype E]

theorem spend_deal (hu : U ∈ g.parts F) (hz : z.Ok)
    (ho : z.origin = live univ z.prize) (ha : z.allow = true)
    (he : z.fresh = live univ z.prize \ M)
    (hy : A₀.fresh y₀ = z.fresh) :
    NetCost.Service z g N M (adjust g F K z.prize a w m M) (live U z.prize)
      ((row g N F K z.prize a w m A₀ v₀ U).last A₀ z.prize z.weight y₀) := by
  by_cases hp : 0 < peak z.prize U
  · have hh := h.authorize hu hp hz ho ha he
    have harrival : ∀ v ∈ (sheet g F K z.prize a w m U).support, v ∈ A₀.fresh y₀ ↔ v ∉ M := by
      intro v hv
      rw [hy,he,mem_sdiff,and_iff_right (support_sub z.prize U hv)]
    have hb := hh.late harrival
      (q:=adjust g F K z.prize a w m M)
      (fun v => (adjust_range h.nn v).1) (fun v => (adjust_range h.nn v).2)
      (fun _ hv => adjust_at hu hv)
    simp only [Line.last,row,ite_eq_left hp,h.cap_name hu hp]
    rw [← (h.root hu).2,← (h.second_named hu hp).2.1]
    exact hb
  obtain ⟨hs,ht,h₁,h₂,h₃,_⟩ := h.dormant hu hp
  change live U z.prize = ∅ at hs
  simp only [Line.last,row,ite_eq_right hp,Flow.late,hs,ht]
  simp only [h₁,h₂,h₃,sum_empty,
    sub_self,zero_mul,mul_zero,sub_zero,add_zero]
  exact (NetCost.empty_service z g N M _).weaken (mul_nonneg (g.bill_nn _) (mark_nn _))

theorem spend_late (hz : z.Ok) (ho : z.origin = live univ z.prize) (ha : z.allow = true)
    (he : z.fresh = live univ z.prize \ M) (hy : A₀.fresh y₀ = z.fresh) :
    NetCost.Service z g N M (adjust g F K z.prize a w m M) (live univ z.prize)
      ((register g N F K z.prize a w m A₀ v₀).last A₀ z.weight y₀) := by
  have hh := NetCost.Service.sum (g.parts F) (fun U => live U z.prize)
    (fun U => (row g N F K z.prize a w m A₀ v₀ U).last A₀ z.prize z.weight y₀)
    (fun _ hu => h.spend_deal hu hz ho ha he hy)
  rw [support_union] at hh
  exact hh

end Field

end
end R65.Stop
