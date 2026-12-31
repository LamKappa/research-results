import RP.SF165.Rate.Graph.Box
import RP.SF165.Rate.Graph.Toggle

/-! Arbitrarily biased complementary directions in the public code.
Every outside row stays fair. A three-set of complementary rows cannot
sum to zero or to the pinned row, by the common linear toggle. -/
namespace R65.Supply.Bias
noncomputable section
open Finset
open R67
open scoped Classical

open R65.Rate.Graph
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V] [Fintype E]
    {G : Ends V E} {v : E → M} {x : E → ℚ} {h : E}

structure Quarter (v : E → M) (h : E) (x : E → ℚ) : Prop where
  head : x h=1
  bounds : ∀ i,i ≠ h → 1/4 ≤ x i ∧ x i ≤ 3/4
  pair : ∀ i j,v i + v j=v h → x i + x j=1
  fair : ∀ i,i ≠ h → ¬ Buddy v h i → x i=1/2

variable [DecidableEq E]

theorem unpaired (c : Code G v) {A : Finset E} (ha : A.card=3)
    (hs : (∑ i ∈ A,v i)=0 ∨ (∑ i ∈ A,v i)=v h) :
    ∃ i ∈ A,¬Buddy v h i := by
  by_contra! ht
  obtain ⟨f,hf,hb,_⟩ := c.toggle h
  have he : ∑ i ∈ A,f (v i)=0 := by
    rw [←map_sum]
    rcases hs with h|h
    · rw [h,map_zero]
    rw [h,hf]
  rw [sum_congr rfl (fun i hi => hb i (ht i hi)),sum_const,ha] at he
  exact (by decide : (3:ℕ) • (1:Bit) ≠ 0) he

theorem enough (c : Code G v) (hx : Quarter v h x) (A : Finset E) (b : E → Bit)
    (hc : 3 ≤ A.card) (hn : h ∉ A)
    (hs : (∑ i ∈ A,v i)=0 ∨ (∑ i ∈ A,v i)=v h) :
    1 ≤ ∑ i ∈ A,Rate.Graph.flip b x i := by
  have hp (i) (hi : i ∈ A) : 1/4 ≤ Rate.Graph.flip b x i := by
    have ht := hx.bounds i (fun e => hn (e ▸ hi))
    exact flip_range ht.1 (by linarith only [ht.2])
  by_cases hm : 4 ≤ A.card
  · have hh := sum_le_sum (s:=A) hp
    rw [sum_const,nsmul_eq_mul] at hh
    linarith only [hh,(show (4:ℚ)≤A.card by exact_mod_cast hm)]
  have h₃ : A.card=3 := by omega
  obtain ⟨i,hi,hu⟩ := unpaired c h₃ hs
  have hf : Rate.Graph.flip b x i=1/2 := by
    rw [Rate.Graph.flip,hx.fair i (fun e => hn (e ▸ hi)) hu]
    split <;> norm_num
  have h₁ := sum_le_sum (s:=A.erase i) fun j hj => hp j (mem_erase.mp hj).2
  rw [sum_const,card_erase_of_mem hi,h₃,nsmul_eq_mul] at h₁
  rw [←add_sum_erase _ _ hi,hf]
  norm_num at h₁
  linarith only [h₁]

theorem enclosed (c : Code G v) (hx : Quarter v h x) :
    InHull G x := by
  have hw (i) : 0 ≤ x i ∧ x i ≤ 1 := by
    rcases eq_or_ne i h with rfl|he
    · rw [hx.head];exact ⟨zero_le_one,le_rfl⟩
    constructor <;> linarith only [hx.bounds i he]
  apply hull_of hw
  intro b S hb
  have hn : (G.cut S).Nonempty := by by_contra! he;simp [Ends.parity,he] at hb
  have ht := c.three hn
  by_cases hm : h ∈ G.cut S
  · rw [←sum_erase_add _ _ hm]
    rcases bit_cases (b h) with h₀|h₀
    · have hs := sum_nonneg (s:=(G.cut S).erase h) (f:=Rate.Graph.flip b x)
        (fun i _ => flip_range (x:=x) (b:=b) (hw i).1 (by simpa using (hw i).2))
      simpa [Rate.Graph.flip,h₀,hx.head] using hs
    have hu : Rate.Graph.flip b x h=0 := by simp [Rate.Graph.flip,h₀,hx.head]
    rw [hu,add_zero]
    have hv := c.zero S
    rw [←sum_erase_add _ _ hm] at hv
    have hz := opposite.mp hv
    by_cases he : 3 ≤ ((G.cut S).erase h).card
    · exact enough c hx _ b he (notMem_erase _ _) (.inr hz)
    have he' : ((G.cut S).erase h).card=2 := by have hd := card_erase_of_mem hm;omega
    obtain ⟨i,j,hij,hp'⟩ := card_eq_two.mp he'
    rw [hp',sum_pair hij] at hz
    have ht' := hx.pair i j hz
    unfold Ends.parity at hb
    rw [←sum_erase_add _ _ hm,hp',sum_pair hij,h₀] at hb
    have hbi : b i=b j := opposite.mp (add_right_cancel (hb.trans (zero_add _).symm))
    rw [hp',sum_pair hij]
    unfold Rate.Graph.flip
    rw [hbi]
    split <;> linarith only [ht']
  exact enough c hx _ b ht hm (.inl (c.zero S))

theorem realize [Fintype V] (c : Code G v) (hx : Quarter v h x) :
    ∃ p : Rate.Graph.Law (M →ₗ[Bit] Bit), p.Supports (fun f => f (v h)=1) ∧
      ∀ i,p.avg (fun f => oneBit (f (v i)))=x i := by
  obtain ⟨p,hp⟩ := c.read_law (enclosed c hx)
  exact ⟨p,pinned (p:=p) (b:=1) (f:=fun f : M →ₗ[Bit] Bit => f (v h))
    ((hp h).trans hx.head),hp⟩

end
end R65.Supply.Bias
