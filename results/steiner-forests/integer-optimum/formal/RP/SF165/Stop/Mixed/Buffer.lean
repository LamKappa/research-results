import RP.SF165.Ledger.Apportion
import RP.SF165.Ledger.Binding
import RP.SF167.MixedLedger

/-! C13 common cutoff. At most one broad retained owner can occur in
a chamber. We count every unknown occurrence meeting that owner's
pivot. This includes timely rows and also the C15 shared receipt when
the owner's own submask equals the final label. -/

namespace R65.Stop.Mixed
noncomputable section
open Finset R67 R67.Era R67.Era.Season R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (mixed nc splitPart doublePart withinOwners waiting
  stranded realUse θ switchable)
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Crown V}
    {key : Mask D → D} {Z : Finset (TrialID V E)} {z : Mask D → Rate.Action}
    {Q : Partition V}


def thin (a : Season.Scene g P F h Y T) (o : Occ V E) :=
  ¬a.known (letter g o) ∧ ∃ J ∈ owners g P F (letter g o),
    senior g P F h T o.1 J ∧ ∃ d ∈ a.pivot J, letter g o d ≠ 0

def buffer (a : Season.Scene g P F h Y T) (o : Occ V E) : ℚ :=
  if thin a o then 1 else 0

theorem buffer_nn (a : Season.Scene g P F h Y T) (o : Occ V E) : 0 ≤ buffer a o := by
  unfold buffer
  split <;> norm_num

set_option maxHeartbeats 900000 in
theorem buffer_local (a : Season.Scene g P F h Y T)
    (hc : ∃ m, ∀ J, a.cap J = m) (hr : r ∈ T) (C : Finset V) :
    (∑ U ∈ localRows g r C, buffer a ⟨r,U⟩) ≤
      2 * ∑ J ∈ presentOwners g P F r C, oversized a r J := by
  let X := (localRows g r C).filter (fun U => thin a ⟨r,U⟩)
  have he : (∑ U ∈ localRows g r C, buffer a ⟨r,U⟩) = (X.card:ℚ) := by
    simp only [buffer,←sum_filter,sum_const,nsmul_eq_mul,mul_one,X]
  rw [he]
  rcases X.eq_empty_or_nonempty with hx | ⟨U,hu⟩
  · rw [hx,card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => big_nn ..)
  obtain ⟨hu,hn,J,hJ,hS,_⟩ := mem_filter.mp hu
  have hdom : J ∈ presentOwners g P F r C := local_person a.clock hr hu hJ
  have hpot (W) (hw : W ∈ X) : W ∈ g.active r.old ∧ ∃ d ∈ a.pivot J,word g W d ≠ 0 := by
    obtain ⟨hw,_,H,hH,hS',ht⟩ := mem_filter.mp hw
    have haux : H ∈ presentOwners g P F r C := local_person a.clock hr hw hH
    have heq := isolated_later a.clock hr (senior_wait hS) (senior_wait hS')
      ((present_at.mp hdom).2.trans (present_at.mp haux).2.symm)
    rw [heq]
    exact ⟨(mem_filter.mp hw).1,ht⟩
  have ho : (⟨r,U⟩ : Occ V E) ∈ book g T := at_book.mpr ⟨hr,(mem_filter.mp hu).1⟩
  obtain ⟨K,hK,hl⟩ := (Brief.indistinct a ho hn).2.2
  have hk : a.cap K < count g P F r K :=
    lt_of_not_ge fun hs => hl ⟨r,hr,U,(mem_filter.mp hu).1,rfl,hs⟩
  have hn' : K ∈ presentOwners g P F r C := local_person a.clock hr hu hK
  have hb := single_le_sum (f:=oversized a r) (fun _ _ => big_nn ..) hn'
  rw [oversized,ite_eq_left hk] at hb
  obtain ⟨m,hm⟩ := hc
  have hh := (width_named g r (a.pivot J) hpot).trans (Nat.mul_le_mul_left 2 (a.basis J).length)
  rw [hm J,←hm K] at hh
  exact le_trans (by exact_mod_cast hh : (X.card:ℚ) ≤ 2*(a.cap K:ℚ))
    (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem buffer_total (a : Season.Scene g P F h Y T) (hc : ∃ m, ∀ J, a.cap J = m) :
    total (book g T) (buffer a) ≤ 2*Season.tiny*g.bill F := by
  rw [total.over,sumOver,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (big_budget a) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  rw [←sum_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ r.pos.le
  have hh := sum_le_sum (s:=clusters g r) fun C _ => buffer_local a hc hr C
  rw [sum_locally (a.clock.sound _ hr) (fun U => buffer a ⟨r,U⟩),
    ←mul_sum,split_chambers a.clock hr] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => big_nn ..)) (by norm_num))

end
end R65.Stop.Mixed
