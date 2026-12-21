import Word3.RankSigned

/-! Discharge the two projection-dependent fields of Readback.Consistent
for the same linear maps and signed input as the A/B/C selection. -/

namespace Word3.Rank
open Finset Carry Grouped Accounting Cell Labels Readback
variable {p d b m n κ g h l k : ℕ} [hp : Fact p.Prime] {x : Instance}

def tags (D : Data ℤ p d) (P : Plan p d h l) : Tags (Dig p h) (Dig p l) where
  left := P.full ∘ D.x
  right := P.full ∘ D.y
  target := P.full ∘ D.z

theorem passes_iff_zero (D : Data ℤ p d) (P : Plan p d h l) (c : ℤ) (r : Pair) :
    pass (tags D P) c r = true ↔ P.full (residual D.x D.y (D.z c) r) = 0 := by
  simp only [pass,tags,residual,map_sub,map_add,sub_eq_zero,Function.comp_apply]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem true_projection (x : Instance) (b m : ℕ) (q : Pattern d) (c : ℤ)
    (P : Plan p (d+1) h l) (r : Pair) (hr : good b m c q r) :
    pass (tags (signedData p x b m q) P) c r = true := by
  rw [passes_iff_zero,signed_error]
  have hz : reduce p (err b m c q r) = 0 := by
    funext i
    simp [reduce,err_at, hr i.val (Nat.le_of_lt_succ i.isLt)]
  rw [hz,map_zero]

theorem losses_eq_aScore {T : Type} [DecidableEq T] (s : Finset ℤ) (f : ℤ → T) :
    losses s f = aScore s f := by
  unfold losses aScore collisions
  rw [card_filter,sum_product]
  apply sum_congr rfl
  intro a _
  rw [card_filter]
  apply sum_congr rfl
  intro b _
  simp [eq_comm,and_comm]

theorem Data.cert_target {A : Type} (D : Data A p d) (P : Plan p d h l)
    {c : A} (hc : c ∈ D.target) (hz : D.cert P k = 0) :
    cTarget (D.records P c) (first D.x) (residual D.x D.y (D.z c)) (P.high ∘ first D.x) k = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz _ hc

theorem live_support (x : Instance) (b m : ℕ) (q : Pattern d) (c : ℤ)
    (P : Plan p (d+1) h l) (e : Dig p h) (hc : c ∈ keys x.C)
    (hz : (signedData p x b m q).cert P k = 0) :
    ((live x (tags (signedData p x b m q) P) c e).image fun r =>
      Word3.Zero.residues p (err b m c q r)).card ≤ 2*p^k := by
  let D := signedData p x b m q
  let R := live x (tags D P) c e
  let w := residual D.x D.y (D.z c)
  have hlabel : Set.InjOn (P.full ∘ first (B := ℤ) D.x) ↑R := by
    intro r hr r' hr' he
    exact Labels.distinct hr hr' he
  have hpass (r : Pair) (hr : r ∈ R) : P.full (w r) = 0 :=
    (passes_iff_zero D P c r).mp (decide_eq_true ((live_iff _ _ _ _ _).mp hr).2.2.2)
  have hsub : R ⊆ fiber (D.records P c) (P.high ∘ first D.x) e := by
    intro r hr
    obtain ⟨ha,hb,he,_⟩ := (live_iff _ _ _ _ _).mp hr
    exact mem_filter.mpr ⟨mem_kept.mpr ⟨⟨(mem_singles.mp ha).1,(mem_singles.mp hb).1⟩,
      hpass _ hr⟩,he⟩
  have hzero : cLocal R (first D.x) w k = 0 :=
    Nat.eq_zero_of_le_zero ((cLocal_le hsub _ _ _).trans (D.cert_target P hc hz).le)
  have hfun : (fun r => Word3.Zero.residues p (err b m c q r)) = representativeVec ∘ w :=
    funext fun r => signed_residue x b m q c r
  rw [hfun]
  exact terminal_image hlabel hpass hzero representativeVec

theorem readback_of_cert {x : Instance} (b m : ℕ) (c : ℤ) (hc : c ∈ keys x.C)
    (P : Pattern d → Plan p (d+1) h l) (sheet : Pattern d → Sheet (Dig p h))
    (hz : ∀ q, (signedData p x b m q).cert (P q) k = 0)
    (h₁ : ∀ q, (sheet q).first = tally x b m c q
      (pieces x (tags (signedData p x b m q) (P q)) c none))
    (h₂ : ∀ q, (sheet q).second = tally x b m c q
      (pieces x (tags (signedData p x b m q) (P q)) c (some none)))
    (h₃ : ∀ q e, (sheet q).data e = required x d b m (2*p^k)
      (live x (tags (signedData p x b m q) (P q)) c e)) :
    Consistent x b m p (2*p^k) c (fun q => tags (signedData p x b m q) (P q)) sheet :=
  ⟨h₁,h₂,h₃,fun q e => live_support x b m q c (P q) e hc (hz q),
    fun q r _ hr => true_projection x b m q c (P q) r hr⟩

end Word3.Rank
