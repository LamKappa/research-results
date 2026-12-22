import RP.SF167.BandGap
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {j : V → ℕ} {D₀ k m n : ℕ}


/-- Keep the huge fixed bound symbolic. -/
def Enough (D₀ k : ℕ) : Prop :=
  0 < k ∧ gap * gap ^ (2*D₀+1) ≤ (k:ℚ)

theorem enough_exists (D₀ : ℕ) : ∃ k : ℕ, Enough D₀ k := by
  refine ⟨60000000000000000 * 60000000000000000 ^ (2*D₀+1),Nat.mul_pos (by decide)
    (Nat.pow_pos (by decide)),?_⟩
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,gap,le_refl]

def Far (p : V → ℚ) (L H : Finset V) :=
  Disjoint L H ∧ ∀ x ∈ L, ∀ y ∈ H, gap*p x ≤ p y

omit [DecidableEq V] in
theorem Far.price (h : Far p L H) (hp : ∀ v ∈ H, 0 < p v) (hy : y ∈ H) :
    gap * peak p L ≤ p y := by
  have hcap : peak p L ≤ p y/gap :=
    peak_le (div_nonneg (hp _ hy).le gap_pos.le) (fun v hv =>
      (le_div_iff₀ gap_pos).mpr (by rw [mul_comm]; exact h.2 _ hv _ hy))
  rw [mul_comm]
  exact (le_div_iff₀ gap_pos).mp hcap

theorem band_spacing (h0 : Enough D₀ k) (hs : Scale p H j) (hd : ¬Separate p H)
    (hL : Far p L H) (hm : m < D₀) (hf : ∀ v ∈ H, j v % D₀ ≠ m) :
    Spaced p L H k := by
  refine ⟨h0.1,hL.1,?_,?_⟩
  · intro v hv
    have h := hL.price hs.pos hv
    unfold gap at h
    unfold margin Δ
    linarith only [h]
  · intro R hr hc
    have h1 : R.Nonempty := card_pos.mp (h0.1.trans_le hc)
    obtain ⟨x,hx,hmin⟩ := exists_min_image R p h1
    have h2 := hs.pos _ (hr hx)
    have h3 : peak p (L ∪ H) ≤ gap ^ (2*D₀+1) * p x := by
      have he := cluster_bound hs hd hm hf (hr hx)
      apply peak_le (mul_nonneg (pow_nonneg gap_pos.le _) h2.le)
      intro v hv
      rcases mem_union.mp hv with h|h
      · have hle := hL.2 _ h _ (hr hx)
        have hx' : p v ≤ p x := by
          rcases le_total (p v) 0 with h'|h'
          · exact h'.trans h2.le
          · exact (le_mul_of_one_le_left h' gap_big).trans hle
        exact hx'.trans ((le_peak _ (hr hx)).trans he)
      exact (le_peak _ h).trans he
    have h4 : (R.card:ℚ)*p x ≤ value p R := by
      simpa [value] using sum_le_sum hmin
    have h5 : gap * peak p (L ∪ H) ≤ value p R := calc
      _ ≤ gap*(gap ^ (2*D₀+1)*p x) := mul_le_mul_of_nonneg_left h3 gap_pos.le
      _ = _ := (mul_assoc _ _ _).symm
      _ ≤ (R.card:ℚ)*p x := mul_le_mul_of_nonneg_right
        (h0.2.trans (by exact_mod_cast hc)) h2.le
      _ ≤ _ := h4
    unfold margin Δ
    unfold gap at h5
    linarith only [h5,peak_nn p (L ∪ H)]

/-- Ordered list of nonempty prize bands, constructed without guessing
any comparison tree. -/
inductive Stacked (p : V → ℚ) (k : ℕ) : Finset V → ℕ → Prop
  | empty : Stacked p k ∅ 0
  | append {L H : Finset V} {n : ℕ} (low : Stacked p k L n)
      (full : H.Nonempty) (sep : Spaced p L H k) : Stacked p k (L ∪ H) (n+1)

theorem Stacked.bound (h : Stacked p k L n) : n ≤ L.card := by
  induction h with
  | empty => simp
  | append _ hn he ih =>
    have := card_pos.mpr hn
    rw [card_union_of_disjoint he.disj]
    omega

theorem stack_extend (h0 : Enough D₀ k) (hs : Scale p H j)
    (hm : m < D₀) (hf : ∀ v ∈ H, j v % D₀ ≠ m)
    (hl : Stacked p k L n) (hL : Far p L H) :
    ∃ t, Stacked p k (L ∪ H) t := by
  induction H using Finset.strongInductionOn generalizing L n with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with rfl|hh
    · exact ⟨n,by simpa using hl⟩
    by_cases he : Separate p H
    · obtain ⟨A,ha,hne,hord⟩ := he
      have hB : H \ A ⊆ H := sdiff_subset
      have h1 : Far p L A := ⟨hL.1.mono_right ha.1,fun _ hx _ hy => hL.2 _ hx _ (ha.1 hy)⟩
      obtain ⟨u,hu⟩ := ih A ha (hs.sub ha.1) (fun _ hx => hf _ (ha.1 hx)) hl h1
      have h2 : Far p (L ∪ A) (H \ A) := by
        refine ⟨disjoint_union_left.mpr ⟨hL.1.mono_right hB,?_⟩,?_⟩
        · exact disjoint_left.mpr (fun _ h1 h2 => (mem_sdiff.mp h2).2 h1)
        intro v hv w hw
        rcases mem_union.mp hv with h|h
        · exact hL.2 _ h _ (hB hw)
        exact hord v h w hw
      obtain ⟨t,ht⟩ := ih _ (sdiff_ssubset ha.1 hne) (hs.sub hB) (fun _ hx => hf _ (hB hx)) hu h2
      rw [union_assoc,union_sdiff_of_subset ha.1] at ht
      exact ⟨_,ht⟩
    · exact ⟨_,.append hl hh (band_spacing h0 hs he hL hm hf)⟩

end Band
end
end R67.Net
