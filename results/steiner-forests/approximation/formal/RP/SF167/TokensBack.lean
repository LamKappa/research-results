import RP.SF167.MeetTokens
namespace R67.Convey
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [DecidableEq I] [DecidableEq E] {S B : Finset I}
    {F : Finset E} {w : I → ℚ} {v : I → E → ℚ} {n : ℕ} {i : I} {e : E}


structure Distribution (S : Finset I) (F : Finset E) (w : I → ℚ) (v : I → E → ℚ)
    (x : I → E → ℚ) : Prop where
  nn : ∀ i, ∀ e,0 ≤ x i e
  full : ∀ i ∈ S,∑ e ∈ F,x i e=w i
  supply : ∀ B ⊆ S,∀ e ∈ F, ∑ i ∈ B,x i e ≤ top v B e

def ledger (t : ↥(tokens S w n) → E × ℕ) (i : I) (e : E) :=
  (((univ : Finset ↥(tokens S w n)).filter fun a =>
     a.val.1=i ∧ (t a).1=e).card:ℚ)/↑n

variable {t : ↥(tokens S w n) → E × ℕ}

theorem slice_count (hi : i ∈ S) (n : ℕ) (w : I → ℚ) :
    ((univ : Finset ↥(tokens S w n)).filter (fun a => a.val.1=i)).card =
      index n (w i) := by
  rw [←card_range (index n (w i))]
  apply card_bij (fun a _ => a.val.2)
  · intro a ha
    have hx := (in_tray.mp a.property).2
    exact mem_range.mpr (by rwa [(mem_filter.mp ha).2] at hx)
  · intro a ha b hb hh
    exact Subtype.ext (Prod.ext
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hh)
  · intro j hj
    exact ⟨⟨(i,j),in_tray.mpr ⟨hi,mem_range.mp hj⟩⟩,
      mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem row_total (h₀ : Scale S F w v n)
    (ht : ∀ a,t a ∈ targets S F w v n a) (hi : i ∈ S) :
    (∑ e ∈ F,ledger t i e) = w i := by
  let H := (univ : Finset ↥(tokens S w n)).filter (fun a => a.val.1=i)
  have hs := sum_fiberwise_of_maps_to (s:=H) (g:=fun a => (t a).1) (t:=F)
    (fun x _ => (in_tray.mp (ht x)).1) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,H,filter_filter,
    slice_count hi] at hs
  simp only [ledger,div_eq_mul_inv,←sum_mul,←Nat.cast_sum]
  rw [hs,h₀.items i hi]
  exact (mul_comm _ _).trans (by rw [←mul_assoc,inv_mul_cancel₀ h₀.pos.ne',one_mul])

theorem column_total (h₀ : Scale S F w v n)
    (hs : Function.Injective t) (ht : ∀ a,t a ∈ targets S F w v n a)
    (hb : B ⊆ S) (he : e ∈ F) :
    (∑ i ∈ B,ledger t i e) ≤ top v B e := by
  let G i := (univ : Finset ↥(tokens S w n)).filter fun a =>
     a.val.1=i ∧ (t a).1=e
  have hd : (↑B : Set I).PairwiseDisjoint G := by
    intro i hi j hj hn
    exact disjoint_left.mpr fun _ hh hk =>
      hn ((mem_filter.mp hh).2.1.symm.trans (mem_filter.mp hk).2.1)
  have hsub : (B.biUnion G).image t ⊆ chips e (index n (top v B e)) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp ha
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hm
    have hv := (in_tray.mp (ht a)).2
    rw [hx,hy] at hv
    have hc : index n (v i e) ≤ index n (top v B e) := by
      apply (Nat.cast_le (α:=ℚ)).mp
      rw [h₀.parts i (hb hi) e he,h₀.cuts B hb e he]
      exact mul_le_mul_of_nonneg_left (dominates hi) h₀.pos.le
    exact mem_product.mpr ⟨mem_singleton.mpr hy,mem_range.mpr (hv.trans_le hc)⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hs,card_biUnion hd,chips,card_product,
      card_singleton,one_mul,card_range] at hc
  have h₁ := (Nat.cast_le (α:=ℚ)).mpr hc
  rw [h₀.cuts _ hb _ he] at h₁
  change (∑ i ∈ B,((G i).card:ℚ)/n) ≤ _
  simp only [div_eq_mul_inv,←sum_mul,←Nat.cast_sum]
  rw [←div_eq_mul_inv,div_le_iff₀ h₀.pos,mul_comm]
  exact h₁

/-- All request subsets share the same physical edge capacity. Rational
unit expansion is used only to prove existence, not to implement a query. -/
theorem distribute (h : Capacity S F w v) :
    ∃ x, Distribution S F w v x := by
  obtain ⟨n,hn⟩ := rescale h
  obtain ⟨t,hu,ht⟩ := allocate h hn
  exact ⟨ledger t,fun i e => div_nonneg (Nat.cast_nonneg _) hn.pos.le,
      fun _ hi => row_total hn ht hi,fun _ hb _ he => column_total hn hu ht hb he⟩
end
end R67.Convey
