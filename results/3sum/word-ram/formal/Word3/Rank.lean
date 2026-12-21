import Word3.RankLive
import Word3.RankGrouping

/-!
Signed three-list interface for the deterministic projection step.
The data required from the correction routine and from the batched readout
are explicit. These results do not assert a Word RAM running-time bound.
-/

namespace Word3.Rank
open Finset Carry Grouped Accounting Labels Readback Cell

variable {p d b m k h l t ell κ g n : ℕ} [hp : Fact p.Prime] {x : Instance} {E : Type}

/-- Exactly the integer comparison that forces the terminal score to zero.
Here d counts the internal carry bits; the vectors have d+1 coordinates. -/
def Threshold (p d k h l t n : ℕ) : Prop :=
  8^(h+(l+t))*p^h*initialC n (d+1) k < p^(2*h*k+(l+t)*k)

def selectedPlan (p : ℕ) [Fact p.Prime] (x : Instance) (b m k h l t : ℕ)
    (S : Pattern d → Returns E p (d+1) ell) (q : Pattern d) :
    Plan p (d+1) h (l+t) :=
  ((signedData p x b m q).finish k h l (S q) t).1

def selectedTags (p : ℕ) [Fact p.Prime] (x : Instance) (b m k h l t : ℕ)
    (S : Pattern d → Returns E p (d+1) ell) (q : Pattern d) :
    Tags (Dig p h) (Dig p (l+t)) :=
  tags (signedData p x b m q) (selectedPlan p x b m k h l t S q)

variable {S : Pattern d → Returns E p (d+1) ell}

theorem selected_bounds (hx : Admissible x n κ g) (hb : 0 < b) (hlt : b < p)
    (hd : 4*n^κ < b^(d+1)) (hk : 0 < k) (h l t : ℕ) (hs : ∀ q, (S q).Valid)
    (q : Pattern d) :
    let D := signedData p x b (n^κ) q
    D.AC (selectedPlan p x b (n^κ) k h l t S q) n k ∧
      (D.finish k h l (S q) t).2.total * p^t ≤ 8^t * (S q).total := by
  have hD := signed_valid hx hb hlt hd q
  have res := Data.finish_bound hD (signed_sizes hx q) hk h l (hs q) t
  exact ⟨res.1,res.2.2⟩

theorem selected_zero (hx : Admissible x n κ g) (hb : 0 < b) (hlt : b < p)
    (hd : 4*n^κ < b^(d+1)) (hk : 0 < k) (hs : ∀ q, (S q).Valid)
    (ht : Threshold p d k h l t n) (q : Pattern d) :
    (signedData p x b (n^κ) q).cert (selectedPlan p x b (n^κ) k h l t S q) k = 0 :=
  (selected_bounds hx hb hlt hd hk h l t hs q).1.zero ht

theorem selected_support (hx : Admissible x n κ g) (hb : 0 < b) (hlt : b < p)
    (hd : 4*n^κ < b^(d+1)) (hk : 0 < k) (hs : ∀ q, (S q).Valid)
    (ht : Threshold p d k h l t n) (q : Pattern d) (j : Fin x.c) (e : Dig p h) :
    ((live x (selectedTags p x b (n^κ) k h l t S q) (x.C j) e).image
      fun r => Word3.Zero.residues p (err b (n^κ) (x.C j) q r)).card ≤ 2*p^k :=
  live_support x b (n^κ) q _ _ e (key_mem _ j) (selected_zero hx hb hlt hd hk hs ht q)

theorem selected_collisions (hx : Admissible x n κ g) (hb : 0 < b) (hlt : b < p)
    (hd : 4*n^κ < b^(d+1)) (hk : 0 < k) (h l t : ℕ)
    (hs : ∀ q, (S q).Valid) (q : Pattern d) :
    let T := selectedTags p x b (n^κ) k h l t S q
    (losses (keys x.A) T.left + losses (keys x.B) T.right) * p^(h+(l+t)) ≤
      8^(h+(l+t)) * (2*n^2) := by
  dsimp only
  rw [losses_eq_aScore,losses_eq_aScore]
  exact (selected_bounds hx hb hlt hd hk h l t hs q).1.a

/-- The D prefix controls all three bucket families. No tail row is used
to obtain this cap, so the tail routine may ignore its own prefix here. -/
theorem middle_buckets (hx : Admissible x n κ g) (hb : 0 < b) (hlt : b < p)
    (hd : 4*n^κ < b^(d+1)) (hk : 0 < k) (h l : ℕ) (q : Pattern d)
    (e : Dig p h × Dig p l) :
    let D := signedData p x b (n^κ) q
    let P := D.middle k h l
    let cap := 8^(h+l)*p^(h+l)*initialB n (d+1) k
    let ok := fun u : ℕ => (u-p^k)^k * p^((h+l)*k) ≤ cap
    ok (fiber D.left (P.full ∘ D.x) e).card ∧
      ok (fiber D.right (P.full ∘ D.y) e).card ∧ ok (fiber D.target (P.full ∘ D.z) e).card := by
  let D := signedData p x b (n^κ) q
  let P := D.middle k h l
  have hv : D.Valid := signed_valid hx hb hlt hd q
  have hB := (Data.middle_bound hv (signed_sizes hx q) hk h l).b
  have ha := bucket_power_le hv.left (P.full ∘ D.x) e k
  have hb' := bucket_power_le hv.right (P.full ∘ D.y) e k
  have hc := bucket_power_le hv.target (P.full ∘ D.z) e k
  have hB' := (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add ha hb') hc)).trans hB
  have split {a b c r cap : ℕ} (hall : (a+b+c)*r ≤ cap) :
      a*r ≤ cap ∧ b*r ≤ cap ∧ c*r ≤ cap := by
    rw [add_mul, add_mul] at hall
    omega
  exact split hB'

theorem selected_readback (hx : Admissible x n κ g) (hb : 0 < b) (hlt : b < p)
    (hd : 4*n^κ < b^(d+1)) (hk : 0 < k) (hs : ∀ q, (S q).Valid)
    (ht : Threshold p d k h l t n) (j : Fin x.c) (sheet : Pattern d → Sheet (Dig p h))
    (h₁ : ∀ q, (sheet q).first = tally x b (n^κ) (x.C j) q
      (pieces x (selectedTags p x b (n^κ) k h l t S q) (x.C j) none))
    (h₂ : ∀ q, (sheet q).second = tally x b (n^κ) (x.C j) q
      (pieces x (selectedTags p x b (n^κ) k h l t S q) (x.C j) (some none)))
    (h₃ : ∀ q e, (sheet q).data e = required x d b (n^κ) (2*p^k)
      (live x (selectedTags p x b (n^κ) k h l t S q) (x.C j) e)) :
    Consistent x b (n^κ) p (2*p^k) (x.C j) (selectedTags p x b (n^κ) k h l t S) sheet :=
  readback_of_cert _ _ _ (key_mem _ j) _ sheet (selected_zero hx hb hlt hd hk hs ht) h₁ h₂ h₃

end Word3.Rank
