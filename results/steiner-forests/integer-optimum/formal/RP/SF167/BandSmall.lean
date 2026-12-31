import RP.SF167.BandTemporary
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}


/-- The two places where the band separation is used. -/
structure Spaced (p : V → ℚ) (L H : Finset V) (k : ℕ) : Prop where
  pos : 0 < k
  disj : Disjoint L H
  unit : ∀ x ∈ H, 3 * margin (peak p L) ≤ Δ * p x
  batch : ∀ S ⊆ H, k ≤ S.card → margin (peak p (L ∪ H)) ≤ Δ * value p S

omit [DecidableEq E] in
theorem Spaced.tolls (h : Spaced p L H k) (hr : R ⊆ H) (hn : R.Nonempty)
    (hm : m ≤ 2*R.card+1) : (m:ℚ)*margin (peak p L) ≤ Δ*value p R := by
  have he := sum_le_sum (s:=R) (fun v hv => h.unit v (hr hv))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at he
  have h1 : m ≤ R.card * 3 := by have := card_pos.mpr hn; omega
  have h2 : (m:ℚ) ≤ R.card * (3:ℚ) := by exact_mod_cast h1
  have h0 : 0 ≤ margin (peak p L) := by unfold margin; have := peak_nn p L; positivity
  unfold value
  linarith only [he,mul_le_mul_of_nonneg_right h2 h0]

variable [Fintype V]

def Table.Short (a : Table g N p (L ∪ H)) (k : ℕ) :=
  ∀ x y S c, S ⊆ L ∪ H → (S ∩ H).card ≤ 3*k →
    g.rooted N x (insert y S) c →
    a.toll x y ≤ reduced p S c - Δ*value p (S ∩ H)

theorem small_case (hp : ∀ v, 0 ≤ p v) (hs : Spaced p L H k) (hd : d.Covers)
    (ha : S ⊆ L ∪ H) (hm : (S ∩ H).card ≤ 3*k)
    (hc : g.rooted N x (insert y S) c) :
    tempCost d H (peak p L) (2*(3*k)+1) x y ≤ reduced p S c - Δ*value p (S ∩ H) := by
  have hsplit : S ∩ H ∪ S ∩ L = S := restrict_split (by rwa [union_comm])
  have hd' : Disjoint (S ∩ H) (S ∩ L) := hs.disj.symm.mono inter_subset_right inter_subset_right
  rcases (S ∩ H).eq_empty_or_nonempty with he|hn
  · have hL : S ⊆ L := by
      rw [he,empty_union] at hsplit
      exact (inter_eq_left.mp hsplit)
    have h1 := hd _ _ _ _ hL hc
    rw [he,show value p ∅ = 0 from sum_empty,mul_zero,sub_zero]
    exact (min'_le _ _ (mem_insert_self _ _)).trans h1
  · have hreal : g.rooted N x (insert y (S ∩ H ∪ S ∩ L)) c := by rwa [hsplit]
    obtain ⟨n,h1,h2⟩ := skeleton hd (peak p L) inter_subset_right hreal
    have h3 := hs.tolls inter_subset_right hn h1
    obtain ⟨a,hv,he⟩ := planPrices_le hp (inter_subset_right (s₁:=S)) (h2.relax
      (Subset.refl _) (show n ≤ 2*(3*k)+1 by omega) le_rfl)
    have hpay := value_sum hd' p
    rw [hsplit] at hpay
    refine (min'_le _ a (mem_insert_of_mem hv)).trans ?_
    unfold net at he
    unfold reduced at he ⊢
    linarith only [hpay,h3,he,congrArg (fun x => Δ*x) hpay]

theorem short_table (hp : ∀ v, 0 ≤ p v) (hs : Spaced p L H k) (hd : d.Covers) :
    Hit g N p ∨ ∃ a : Table g N p (L ∪ H), Table.Short a k := by
  rcases temporary (b:=peak p L) hp le_rfl hs.disj d (2*(3*k)+1) with hit|⟨a,ha⟩
  · exact .inl hit
  refine .inr ⟨a,?_⟩
  intro x y S c h1 h2 h3
  rw [ha]
  exact small_case hp hs hd h1 h2 h3

end Band
end
end R67.Net
