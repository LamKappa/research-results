import RP.SF165.Stop.Ordinary
import RP.SF165.Stop.Unraised
import RP.SF165.Stop.Recut

/-! The second-place recursion is discharged for every real stable
forest and every adaptive process satisfying the two exact marginal
inequalities. It has no assumption on the number of recut pieces. -/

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

variable {j : V} {Y₀ : Type} {A₀ : Flow V Y₀}

variable [Fintype E]

theorem step_card (hp : ∀ v, 0 ≤ p v)
    (hs : Sound g N p f F S B) (hr : f.best S r) (hj : f.best (S.erase r) j)
    (A₀ : Flow V Y₀) :
    let o := card g N p A₀ f F S B
    ∃ l D, Offer.Direct A₀ o D ∧
      Offer.Splice (Good g N p A₀ f) o j (f.afterTwo S) p l D := by
  obtain ⟨c,hc,hn,hl,he,hv,hq,hw⟩ := simple hp hs hr
  have hf : f.ordered c.p c.names := by rw [hc.price,hn];exact hs.order
  have ht : f.best c.names c.root := by rw [hv,hn];exact hr
  have hpaid : ∀ v ∈ c.support, v ∉ B → v = c.root := by
    rw [hl,hv]
    exact fun _ h₁ h₂ => (hs.paid _ h₁ h₂).unique hr
  have hun : c.q = c.p := hq.trans hc.price.symm
  have ready : Crop g N p c f j B := by
    refine ⟨hc,?_,hf,ht,?_,?_,?_,hl.symm ▸ hs.pending,hpaid⟩
    · rw [← hw];exact zero_loss hc.sound
    · rw [hv,hn];exact hj
    · rw [hv,hl];exact hr.1
    rw [hv,hl];exact hj.1
  let D₀ := g.bill c.edges + p c.root - ∑ v ∈ c.support, c.credit f v
  have hd : D₀ ≤ ∑ v ∈ c.tails j, c.lastLeaf f v := by
    have hh := leaf_total hc.sound hun hf ht j
    rw [hw,hc.price] at hh
    exact hh
  have eq₁ : baseline g c = g.bill c.edges + p c.root := by
    rw [baseline,hw,hc.price,loss,sub_self,sub_zero]
  have eq₂ : c.tails j = f.afterTwo S := by
    rw [tails,hl,hv,Preference.after_two hr hj]
  have hp₀ : peak p S = p r := hr.peak hs.order (hp _)
  have Eq : rootOrder g N p A₀ c j B = card g N p A₀ f F S B := by
    rw [rootOrder,eq₂,eq₁,hl,he,hv,card,hp₀]
  intro o
  refine ⟨c.lastLeaf f,D₀,?_,?_⟩
  · have hdd := offer_direct (A₀:=A₀) hc hf ht ready.sub hpaid
      (∑ v ∈ c.tails j, p v)
    unfold o
    rw [← Eq,rootOrder,eq₁]
    exact hdd
  unfold o
  rw [← Eq,← eq₂]
  exact ready.splice A₀ hd

theorem universal (g : Net V E D) (N : Finset E) (f : Preference V)
    (hp : ∀ v, 0 ≤ p v) (A₀ : Flow V Y₀) :
    Offer.Stable A₀ (Good g N p A₀ f) := by
  refine ⟨fun _ h => Good.nonneg hp h,?_⟩
  intro o ho
  obtain ⟨F,S,B,hs,rfl⟩ := ho
  rcases le_or_gt S.card 1 with h|h
  · exact .inl (trivial_card hp h _ _ _ _ _ _)
  obtain ⟨r,hr⟩ := f.best_in (card_pos.mp (by omega : 0 < S.card))
  have h₁ : (S.erase r).Nonempty := card_pos.mp (by rw [card_erase_of_mem hr.1];omega)
  obtain ⟨j,hj⟩ := f.best_in h₁
  obtain ⟨l,D,hd,hc⟩ := step_card hp hs hr hj A₀
  exact .inr ⟨j,f.afterTwo S,p,l,D,hd,hc⟩

end Body

end
end R65.Stop
