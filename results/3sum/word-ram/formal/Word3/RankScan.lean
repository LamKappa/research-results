import Word3.RankConstruction
import Word3.RankPlanMean
import Word3.RankTail

/-!
One deterministic scan for each kind of row. Scores here are their mathematical
values. RankGrouping proves how to realize the rank tests by grouped counts.
The theorem on screened tail candidates also covers a failed final C test.
-/

namespace Word3.Rank
open Finset

structure Checks (M : Type) where
  first : Test M
  second : Test M
  third : Test M

variable {p d k K h l ell : ℕ} [hp : Fact p.Prime] {A E : Type}

def Checks.Sound {M : Type} [Fintype M] (R : Checks M) : Prop :=
  R.first.Mean ∧ R.second.Mean ∧ R.third.Mean

def chooseIndex (p d K : ℕ) (R : Checks (Index p d K)) : Index p d K :=
  (Test.pick R.first R.second R.third (order p d K)).getD 0

theorem chooseIndex_spec {R : Checks (Index p d K)} (hs : R.Sound) :
    Test.pick R.first R.second R.third (order p d K) = some (chooseIndex p d K R) ∧
    Test.Accepted R.first R.second R.third (chooseIndex p d K R) := by
  obtain ⟨i,hi,hc⟩ := Test.pick_complete hs.1 hs.2.1 hs.2.2 (order p d K) (order_complete p d K)
  simpa [chooseIndex,hi] using hc

def chooseRow (p d K : ℕ) [Fact p.Prime] (R : Checks (Index p d K)) : Row p d :=
  menu p d K (chooseIndex p d K R)

namespace Data
variable [DecidableEq A] (D : Data A p d) (P : Plan p d h l)

/-- High rows test all three bucket families and split C cells. -/
def highChecks (k : ℕ) : Checks (Index p d (2*k)) where
  first := ⟨p,1,D.collision P,fun i => D.collision (P.highStep (menu p d (2*k) i))⟩
  second := ⟨p^k,p,D.bucket P k,fun i => D.bucket (P.highStep (menu p d (2*k) i)) k⟩
  third := ⟨p^(2*k),p,D.cert P k,fun i => D.cert (P.highStep (menu p d (2*k) i)) k⟩

/-- D rows test all three bucket families but keep C cells intact. -/
def middleChecks (k : ℕ) : Checks (Index p d (2*k)) where
  first := ⟨p,1,D.collision P,fun i => D.collision (P.lowStep (menu p d (2*k) i))⟩
  second := ⟨p^k,p,D.bucket P k,fun i => D.bucket (P.lowStep (menu p d (2*k) i)) k⟩
  third := ⟨p^k,1,D.cert P k,fun i => D.cert (P.lowStep (menu p d (2*k) i)) k⟩

def tailChecks (S : Returns E p d ell) (k : ℕ) : Checks (Index p d (2*k)) where
  first := ⟨p,1,D.collision P,fun i => D.collision (P.lowStep (menu p d (2*k) i))⟩
  second := ⟨p,1,S.total,fun i => (S.trial (menu p d (2*k) i)).total⟩
  third := ⟨p^k,1,D.cert P k,fun i => D.cert (P.lowStep (menu p d (2*k) i)) k⟩

def highNext (k : ℕ) : Plan p d (h+1) l :=
  P.highStep (chooseRow p d (2*k) (D.highChecks P k))

def middleNext (k : ℕ) : Plan p d h (l+1) :=
  P.lowStep (chooseRow p d (2*k) (D.middleChecks P k))

def tailNext (S : Returns E p d ell) (k : ℕ) :
    Plan p d h (l+1) × Returns E p d ell :=
  let r := chooseRow p d (2*k) (D.tailChecks P S k)
  (P.lowStep r,S.trial r)

variable {D} {S : Returns E p d ell}

theorem high_sound (hd : D.Valid) (hk : 0 < k) : (D.highChecks P k).Sound := by
  have hm := menu_balanced p d (2*k)
  have ref := fun m => P.highStep_refines (menu p d (2*k) m)
  exact ⟨collision_mean (p := p) hd hm (by omega) ref,
    D.bucket_mean hm hk (by omega) ref,D.cert_mean_high P hm hk le_rfl⟩

theorem middle_sound (hd : D.Valid) (hk : 0 < k) : (D.middleChecks P k).Sound := by
  have hm := menu_balanced p d (2*k)
  have ref := fun m => P.lowStep_refines (menu p d (2*k) m)
  exact ⟨collision_mean (p := p) hd hm (by omega) ref,
    D.bucket_mean hm hk (by omega) ref,D.cert_mean_low P hm (by omega)⟩

theorem tail_sound (hd : D.Valid) (hs : S.Valid) (hk : 0 < k) :
    (D.tailChecks P S k).Sound := by
  have hm := menu_balanced p d (2*k)
  have ref := fun m => P.lowStep_refines (menu p d (2*k) m)
  exact ⟨collision_mean (p := p) hd hm (by omega) ref,
    Returns.total_mean (p := p) hm (by omega) hs,D.cert_mean_low P hm (by omega)⟩

theorem high_pass (hd : D.Valid) (hk : 0 < k) :
    D.collision (D.highNext P k) * p ≤ 8 * 1 * D.collision P ∧
    D.bucket (D.highNext P k) k * p^k ≤ 8 * p * D.bucket P k ∧
    D.cert (D.highNext P k) k * p^(2*k) ≤ 8 * p * D.cert P k :=
  (chooseIndex_spec (high_sound P hd hk)).2

theorem middle_pass (hd : D.Valid) (hk : 0 < k) :
    D.collision (D.middleNext P k) * p ≤ 8 * 1 * D.collision P ∧
    D.bucket (D.middleNext P k) k * p^k ≤ 8 * p * D.bucket P k ∧
    D.cert (D.middleNext P k) k * p^k ≤ 8 * 1 * D.cert P k :=
  (chooseIndex_spec (middle_sound P hd hk)).2

theorem tail_pass (hd : D.Valid) (hs : S.Valid) (hk : 0 < k) :
    D.collision (D.tailNext P S k).1 * p ≤ 8 * 1 * D.collision P ∧
    (D.tailNext P S k).2.total * p ≤ 8 * 1 * S.total ∧
    D.cert (D.tailNext P S k).1 k * p^k ≤ 8 * 1 * D.cert P k :=
  (chooseIndex_spec (tail_sound P hd hs hk)).2

theorem screened_work {k : ℕ} (D : Data A p d) (hs : S.Valid)
    (i : Index p d (2*k)) (Y Ystar budget : ℕ) (ht : S.total*Y ≤ budget)
    (ok : (D.tailChecks P S k).second.Pass i) :
    (S.trial (menu p d (2*k) i)).count (chosenLevel ell (Y*p) Ystar) * Ystar ≤ 8*budget := by
  apply Returns.work_after_screen (hs.step _)
  rw [mul_comm Y,mul_left_comm]
  have h : (S.trial (menu p d (2*k) i)).total * p ≤ 8*1*S.total := ok
  rw [mul_one] at h
  calc
    _ = (S.trial (menu p d (2*k) i)).total * p * Y := by ring
    _ ≤ 8*S.total*Y := Nat.mul_le_mul_right _ h
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ht

end Data
end Word3.Rank
