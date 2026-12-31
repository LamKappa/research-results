import RP.SF165.Rate.Graph.Marks
import RP.SF165.Rate.Graph.Occupancy
import RP.SF165.Rate.Graph.Quarter

namespace R65.Rate.Graph.Zone
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] [Fintype V] {G : Ends V E} {v : E → M} {h e i j : E}
  {Z : Zone G h} {r : Bool} {S : Finset V} {p : Bool → E} {W : Submodule Bit M}

theorem one_position (c : Code G v) (hp : Z.Order p) (hs : Z.Isolated r i S)
    (hd : Set.InjOn (W.mkQ ∘ v) (Z.along S))
    (hu : ∀ e ∈ Z.along S,Z.Eligible v W p e) (hg : ∃ e,Z.High e) :
    8 ≤ 2*(Z.along S).card + (Z.small (Z.along S)).card + Z.toll v W p r S := by
  have he := partial_one c hp hs.one
  have hn := hs.card_min c
  have hx := hs.one.toll_pos v W p
  by_cases ht : (Z.along S).card=2
  · have hm := hs.toll_three c hp ht hd hu hg
    omega
  omega

theorem position (c : Code G v) (hw : v h ∈ W) (hp : Z.Order p) (hs : S ⊆ Z.nodes)
    (hn : (Z.along S).Nonempty)
    (hd : Set.InjOn (W.mkQ ∘ v) (Z.along S))
    (hu : ∀ e ∈ Z.along S,Z.Eligible v W p e) (hg : ∃ e,Z.High e)
    (hv : ∀ e ∈ Z.along S,v e ∉ whole v h) :
    8 ≤ 2*(Z.along S).card + (Z.small (Z.along S)).card +
      Z.toll v W p false S + Z.toll v W p true S := by
  have h₂ := singleton_free c hn hv
  rcases Z.port_cases false S with a|a|⟨i,a⟩
  · rcases Z.port_cases true S with b|b|⟨j,b⟩
    · have h := along_both hn
      have hx := (c.mincut h.1 h.2).trans (card_le c hs)
      rw [a,b,card_empty] at hx
      by_cases h₃ : (Z.along S).card = 3
      · have ht := empty_two c hp a b h₃ hu
        omega
      omega
    · rw [toll_full c hw hp b]
      omega
    have ht := one_position c hp (show Z.Isolated true j S from ⟨hs,b,a⟩) hd hu hg
    omega
  · rw [toll_full c hw hp a]
    omega
  rcases Z.port_cases true S with b|b|⟨j,b⟩
  · have ht := one_position c hp (show Z.Isolated false i S from ⟨hs,a,b⟩) hd hu hg
    omega
  · rw [toll_full c hw hp b]
    omega
  have ha := a.toll_pos v W p
  have hb := b.toll_pos v W p
  by_cases ht : (Z.along S).card = 2
  · have h₃ := both_two c a b ht
    omega
  omega

variable {A : Finset E}

local instance colorDec (Z : Zone G h) (A : Finset E) : DecidableEq (Z.Color A) :=
  Classical.typeDecidableEq _

set_option maxHeartbeats 350000 in
theorem total_position (c : Code G v) (hw : v h ∈ W) (hp : Z.Order p)
    (ha : A ⊆ Z.inside) (hd : Set.InjOn (W.mkQ ∘ v) A)
    (hu : ∀ e ∈ A,Z.Eligible v W p e) (hg : ∃ e,Z.High e) (hv : ∀ e ∈ A,v e ∉ whole v h) :
    8*(Z.reduced A).active.card ≤ 4*A.card + 2*(Z.small A).card + 8 := by
  let T := (Z.reduced A).active
  let B := Z.small A
  let X := fun t => Z.part A t
  have H (t) (ht : t ∈ T) :
      8 ≤ 2*(Z.along (X t)).card + (B ∩ Z.along (X t)).card +
        Z.toll v W p false (X t) + Z.toll v W p true (X t) := by
    have hs : Z.along (X t) ⊆ A := part_edges _
    have he : B ∩ Z.along (X t) = Z.small (Z.along (X t)) := by
      ext i
      simp only [B,small,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
    rw [he]
    have hn : (Z.along (X t)).Nonempty := part_nonempty (Z:=Z) (A:=A) (t:=t) ha ht
    exact position (S:=X t) c hw hp (part_sub (Z:=Z) (A:=A) t) hn
      (fun _ h₁ _ h₂ h₃ => hd (hs h₁) (hs h₂) h₃)
      (fun _ he => hu _ (hs he)) hg fun _ he => hv _ (hs he)
  have hsum := sum_le_sum (s:=T) H
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hsum
  have hq (r) : (∑ t ∈ T,Z.toll v W p r (X t)) ≤ 4 :=
    (Z.charge_attached A T r (mark v W h p r)).trans_eq (mark_total c hw hp r)
  have h₁ : ∑ t ∈ T,(Z.along (X t)).card ≤ 2*A.card := Z.charge_total A T
  have h₂ : ∑ t ∈ T,(B ∩ Z.along (X t)).card ≤ 2*B.card := Z.charge_along A B T
  have hl := hq false
  have hr := hq true
  change 8*T.card ≤ 4*A.card + 2*B.card + 8
  omega

end
end R65.Rate.Graph.Zone
