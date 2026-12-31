import RP.SF165.Stop.Physical
import RP.SF165.Stop.Channel
import RP.SF165.Stop.Degrees
import RP.SF165.Stop.Bypass

/-! Turn a single lifted witness into real subset removal, paying even
for unclaimed intermediate pieces. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v r : V} {p q d : V → ℚ} {w : E → ℚ} {a b t : ℚ}

namespace Body
open Cut Cut.Scan
variable {c : Scan V E} {f : Preference V} {n : ℕ}

theorem Actual.convert (h : Actual g N p c) (hx : x ∈ c.names) (hy : y ∈ c.names)
    (hv : ∀ u ∈ A, u ∈ c.names ∧ b ≤ c.q u)
    (hc : PathCut c.side c.edges c.names c.q c.w x y b T) :
    NetCost.Channel (changed g c.w) c.edges c.support A p x y b T := by
  have hsub : c.support ⊆ c.names := live_sub _ _
  constructor
  · intro i hi
    apply (changed g c.w).in_path.mpr
    refine ⟨hc.sub hi,?_⟩
    intro hw
    have hm : Same c.side {i} x y := (h.read (singleton_subset_iff.mpr (hc.sub hi)) hx hy).mp
      (by rw [sdiff_singleton_eq_erase]; exact hw)
    exact hc.splits i hi (hm _ (mem_singleton_self _))
  · intro u hu _
    obtain ⟨hm,hv'⟩ := hv _ hu
    rcases hc.covers _ hm hv' with hh|hh
    · exact .inl ((h.read hc.sub hx hm).mpr hh.symm)
    exact .inr ((h.read hc.sub hy hm).mpr hh.symm)
  intro B hb ha _ hn ho
  have hB := hb.trans hsub
  have h₀ : Apart c.side T B := fun _ hu _ hw he =>
    ha _ hu _ hw ((h.read hc.sub (hB hu) (hB hw)).mpr he)
  have h₁ := hc.pays B hB h₀
    (fun _ hv he => hn _ hv ((h.read hc.sub hx (hB hv)).mpr he.symm))
    (fun _ hv he => ho _ hv ((h.read hc.sub hy (hB hv)).mpr he.symm))
  rw [changed_bill g (fun _ hi => h.sound.cost _ (hc.sub hi))]
  exact (add_le_add le_rfl (sum_le_sum fun _ hv =>
    (congrFun h.price _).symm.trans_le (h.sound.prize _ (hB hv)).2.1)).trans h₁

theorem Actual.at_level (h : Actual g N p c)
    (hx : x ∈ c.active n) (hy : y ∈ c.active n)
    (hw : ∀ u ∈ A, u ∈ c.names ∧ c.mesh.time (n+1) ≤ c.q u)
    (hne : ¬Same c.side (c.cuts n) x y) :
    ∃ T, NetCost.Channel (changed g c.w) c.edges c.support A p x y
      (c.mesh.time (n+1)) T := by
  obtain ⟨T,ht⟩ := channel h.sound (true_shown h.sound _ hx)
    (true_shown h.sound _ hy) hne
  exact ⟨T,h.convert (live_iff.mp hx).1 (live_iff.mp hy).1 hw ht⟩

theorem Actual.discounts (h : Actual g N p c) (hx : x ∈ c.names) (f : Preference V) :
    0 ≤ c.credit f x ∧ c.credit f x ≤ p x ∧ c.credit f x ≤ c.q x := by
  have hh := credit_bounds h.sound f hx
  exact ⟨hh.1,hh.2.trans_eq (congrFun h.price _),hh.2.trans (h.sound.prize _ hx).2.1⟩

theorem Actual.quote (h : Actual g N p c) (hf : f.ordered c.p c.names)
    (hd : x ≠ y) (hpos : 0 < c.credit f x) (hle : c.credit f x ≤ c.credit f y)
    (hv : ∀ u ∈ A, u ∈ c.names ∧ c.credit f x ≤ c.q u) :
    ∃ T, NetCost.Channel (changed g c.w) c.edges c.support A p x y (c.credit f x) T := by
  obtain ⟨i,_,hi,he⟩ := Mesh.last_at hpos
  have he' : c.credit f x = c.mesh.time (i+1) := he
  have hy' := credit_at hf ((c.mesh.rising (Nat.lt_succ_self i)).trans_le (he'.ge.trans hle))
  rw [he']
  apply h.at_level (f.sub _ _ _ hi) (f.sub _ _ _ hy')
  · exact fun v hu => ⟨(hv _ hu).1,he'.ge.trans (hv v hu).2⟩
  exact fun hxy => hd (f.apart _ _ _ _ hi _ hy' hxy)

end Body

end
end R65.Stop
