import RP.SF165.Rate.Graph.Components

namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e : E}
  {Z : Zone G h} {A : Finset E}

theorem charge_along (Z : Zone G h) (A B : Finset E) (T : Finset (Z.Color A)) :
    ∑ t ∈ T, (B ∩ Z.along (Z.part A t)).card ≤ 2*B.card := by
  have ht (t : Z.Color A) : (B ∩ Z.along (Z.part A t)).card =
      ∑ i ∈ B,if i ∈ Z.along (Z.part A t) then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    apply congrArg Finset.card
    ext i
    exact mem_inter.trans mem_filter.symm
  simp only [ht]
  rw [sum_comm]
  have hi (i : E) (_ : i ∈ B) :
      (∑ t ∈ T, if i ∈ Z.along (Z.part A t) then (1:ℕ) else 0) ≤ 2 := by
    rw [sum_boole,Nat.cast_id]
    apply le_trans _ (card_le_two (a:=Z.shade A (G.a i)) (b:=Z.shade A (G.b i)))
    apply card_le_card
    intro t hn
    have hc := G.mem_cut.mp (mem_along.mp (mem_filter.mp hn).2).2
    simp only [part,mem_filter] at hc
    simp only [mem_insert,mem_singleton]
    by_cases ha : Z.shade A (G.a i)=t
    · exact .inl ha.symm
    have hb : Z.shade A (G.b i)=t := by tauto
    exact .inr hb.symm
  exact (sum_le_card_nsmul B _ 2 hi).trans_eq (by simp [Nat.mul_comm])

theorem charge_total (Z : Zone G h) (A : Finset E) (T : Finset (Z.Color A)) :
    ∑ t ∈ T, (Z.along (Z.part A t)).card ≤ 2*A.card := by
  have h := Z.charge_along A A T
  simpa only [fun t => inter_eq_right.mpr (part_edges (Z:=Z) (A:=A) t)] using h

theorem charge_attached (Z : Zone G h) (A : Finset E) (T : Finset (Z.Color A)) (r : Bool)
    (w : E → ℕ) :
    (∑ t ∈ T, ∑ i ∈ Z.attached r (Z.part A t),w i) ≤ ∑ i ∈ Z.ports r,w i := by
  simp only [attached,sum_filter]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro i _
  calc
    _ ≤ ∑ t ∈ T,if Z.shade A (Z.tip r i)=t then w i else 0 := by
      apply sum_le_sum
      intro t _
      by_cases h : Z.tip r i ∈ Z.nodes <;> simp [part,h]
    _ ≤ _ := by rw [sum_ite_eq];split <;> omega

theorem count_attached (Z : Zone G h) (A : Finset E) (T : Finset (Z.Color A)) (r : Bool) :
    (∑ t ∈ T,(Z.attached r (Z.part A t)).card) ≤ 2 := by
  have h := Z.charge_attached A T r (fun _ => 1)
  have he := Z.port_count r
  simp only [sum_const,smul_eq_mul,mul_one] at h
  omega

theorem along_both {S : Finset V} (hne : (Z.along S).Nonempty) :
    (∃ x ∈ G.verts,x ∈ S) ∧ (∃ x ∈ G.verts,x ∉ S) := by
  obtain ⟨i,hi⟩ := hne
  have h := G.mem_cut.mp (mem_along.mp hi).2
  by_cases he : G.a i ∈ S
  · exact ⟨⟨_,G.a_mem i,he⟩,⟨_,G.b_mem i,by tauto⟩⟩
  exact ⟨⟨_,G.b_mem i,by tauto⟩,⟨_,G.a_mem i,he⟩⟩

theorem basic_count (c : Code G v) (ha : A ⊆ Z.inside) :
    3*(Z.reduced A).active.card ≤ 2*A.card+4 := by
  let T := (Z.reduced A).active
  have he (t) (ht : t ∈ T) := along_both (part_nonempty ha ht)
  have bound (t) (ht : t ∈ T) :
      3 ≤ (Z.along (Z.part A t)).card + (Z.attached false (Z.part A t)).card +
        (Z.attached true (Z.part A t)).card :=
    (c.mincut (he t ht).1 (he t ht).2).trans (card_le c (part_sub _))
  have hsum := sum_le_sum (s:=T) bound
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib] at hsum
  have h₁ := Z.charge_total A T
  have h₂ := Z.count_attached A T false
  have h₃ := Z.count_attached A T true
  change 3*T.card ≤ _
  omega

end
end R65.Rate.Graph.Zone
