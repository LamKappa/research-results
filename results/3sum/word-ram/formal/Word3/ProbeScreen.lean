import Word3.ProbeHistory

/-! Integer form of (33)–(34) along the actual deterministic plan. The
screened-trial bound applies before the expensive rank test. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {α G T H A J I : Type} {m k d v : ℕ}
  [Fintype G] [DecidableEq G]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I]
  (b : Block G T H (A × J) A k) (R : Rows I (ell p d) k)
  (X : Rank.Data α p m) 
  [DecidableEq α] {h l : ℕ} (E : Split p h l d (Hi I H A) (Band I T J)) (K : ℕ)

variable [Fintype T] [Fintype H] [Fintype A] [Fintype J] {n B Ystar : ℕ}

def initialScore (B : ℕ) :=
  (ell p d + 1) * initial p d b I (p^K+B) * 2^ell p d

theorem bound33 (hd : X.Valid) (hn : X.Sizes n) (hk : 0 < K)
    (hc : enough p m n h l K B) (u : Level p d) :
    (startEvents b R X E K).count u ≤ initial p d b I (p^K+B) * 2^u.val := by
  obtain ⟨hx,hy,hz⟩ := middle_caps E X (0 : Rank.Dig p m →ₗ[ZMod p] Rank.Dig p 0) hd hn hk hc
  change ((events b R (projected X (middle E X K) (0 : Rank.Dig p m →ₗ[ZMod p] Rank.Dig p 0))).filter
    fun e => e.1 = u).card ≤ _
  rw [card_filter,events,sum_sigma,Fintype.sum_eq_single u]
  · simp only [ite_true,sum_const,smul_eq_mul,mul_one]
    exact byLevel_bound b R _ hx hy hz _
  · intro j hj
    simp [hj]

theorem initial_bound (hd : X.Valid) (hn : X.Sizes n) (hk : 0 < K)
    (hc : enough p m n h l K B) :
    (startEvents b R X E K).total ≤ initialScore (p:=p) (d:=d) (I:=I) b K B :=
  Rank.Returns.total_initial (bound33 b R X E K hd hn hk hc)

theorem prefix_bound (hp : 4 < p) (hd : X.Valid) (hn : X.Sizes n) (hk : 0 < K)
    (hc : enough p m n h l K B) (v : ℕ) :
    (history b R X E K v).2.total * p^v ≤ 8^v * initialScore (p:=p) (d:=d) (I:=I) b K B := by
  have h0 : (startEvents b R X E K).Valid := report_valid _ _ _ _ _ hp
  exact (X.finish_bound hd hn hk h l h0 v).2.2.trans
    (Nat.mul_le_mul_left _ (initial_bound b R X E K hd hn hk hc))

variable (v : ℕ) (rh : Codec (Direct p d × Phys.Inter I G))
    (lh : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) (Rank.Dig p v)))
    (l' : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) (Rank.Dig p (v+1))))

theorem level34 (hp : 4 < p) (hd : X.Valid) (hn : X.Sizes n) (hk : 0 < K)
    (hc : enough p m n h l K B) (Ystar : ℕ) :
    lengths b R X (middle E X K) (tailMap b R X E K v) rh lh
      (Rank.chosenLevel (ell p d) (p^v) Ystar) * Ystar ≤
        8^v * initialScore (p:=p) (d:=d) (I:=I) b K B := by
  have hu := prefix_bound b R X E K hp hd hn hk hc v
  rw [same_report,report_total b R X _ _ rh lh] at hu
  exact bound34 b R X _ _ rh lh hp _ _ _ hu

theorem trial34 (hp : 4 < p) (hd : X.Valid) (hn : X.Sizes n) (hk : 0 < K)
    (hc : enough p m n h l K B) (Ystar : ℕ) (i : Rank.Index p m (2*K))
    (ok : (checks b R X E K v).second.Pass i) :
    lengths b R X (middle E X K) (trialMap b R X E K v i) rh l'
      (Rank.chosenLevel (ell p d) (p^(v+1)) Ystar) * Ystar ≤
        8^(v+1) * initialScore (p:=p) (d:=d) (I:=I) b K B := by
  have ht := prefix_bound b R X E K hp hd hn hk hc v
  have h0 : (history b R X E K v).2.Valid := by rw [same_report]; exact report_valid _ _ _ _ _ hp
  have hs := Rank.Data.screened_work (P:=(history b R X E K v).1) X h0 i (p^v) Ystar _ ht ok
  rw [same_trial,report_count b R X _ _ rh l'] at hs
  rw [pow_succ p v,pow_succ' 8 v,mul_assoc 8]
  exact hs

end Word3.Probe
