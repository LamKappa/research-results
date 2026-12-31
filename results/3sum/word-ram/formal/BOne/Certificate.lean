import BOne.Stock

/-! One *actual* coding for all powers of the local block, simultaneous
signed correction, and all three support bounds. There is no hypothesized
oracle for the three counts. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 280000
namespace BOne.Seven
open BOne.Flag BOne.Shell Finset
open scoped Classical

structure Certificate (p m J b : ℕ) [Fact p.Prime] extends Stock p m J where
  posJ : 0 < J
  posb : 0 < b
  ratio : b*shiftBits = J*betaBits
  slack : Slack J (length p m)
  g : Change S (Chunk J (length p m)) J
  unitCost : Good (depth g) (fun _ => 1)
  viewsCost : Good (depth g) (fun d => (book.windows d).views)
  missCost : Good (depth g) (fun d => (book.windows d).missing)

variable {p m J b s : ℕ} [Fact p.Prime]

theorem make_certificate (hl : tagBits ≤ digits p) (hj : 0 < J) (hb : 0 < b)
    (hr : b*shiftBits = J*betaBits) (hs : Slack J (length p m)) :
    Nonempty (Certificate p m J b) := by
  obtain ⟨B⟩ := make_stock hl hj hs
  have hk : 0 < length p m := by have := hs.large;omega
  obtain ⟨g,ha,hv,hu⟩ := good_flag S (chunk_size hj hk) hj (fun _ => 1)
    (fun d => (B.book.windows d).views) (fun d => (B.book.windows d).missing)
  exact ⟨⟨B,hj,hb,hr,hs,g,ha,hv,hu⟩⟩

theorem eventually_certified (hl : tagBits ≤ digits p) (hj : 0 < J) (hb : 0 < b)
    (hr : b*shiftBits = J*betaBits) :
    ∀ᶠ m : ℕ in Filter.atTop, Nonempty (Certificate p m J b) := by
  filter_upwards [eventual_digit_slack J p (Fact.out : p.Prime).one_lt] with m hs
  exact make_certificate hl hj hb hr hs

namespace Certificate

variable (B : Certificate p m J b)

/-- Use the same decision procedure as the abstract flag/dictionary lemmas. -/
abbrev support {V K : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    (g : Change K V J) (b s : ℕ) := (depth g).live (b*s) s
abbrev Active (s : ℕ) := support B.g b s
abbrev Letters := Space J (length p m)
abbrev pane (d : Fin s → Space J (length p m)) := Windows.tensor B.book.windows d

private theorem pay {a q n t K j B : ℕ}
    (hd : volume betaBits K ≤ q^B)
    (hf : 3*(j+2) ≤ 2^K)
    (he : n ≤ volume (a+betaBits) K)
    (bound : q^(B*s) * t ≤ (3*((j+2)*n))^s) :
    t ≤ volume (a+1) (K*s) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=s) (volume_pos betaBits K))
  have hq : 3*(j+2) ≤ volume 1 K := by rw [volume,one_mul];exact hf
  calc
    _ ≤ q^(B*s)*t := by rw [pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)
    _ ≤ (3*((j+2)*n))^s := bound
    _ ≤ (volume 1 K * volume (a+betaBits) K)^s := by
      rw [←mul_assoc]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul hq he) _
    _ = _ := by
      rw [volume_mul,volume_pow,volume_pow,volume_mul]
      exact congrArg (fun r => volume r (K*s)) (by omega)

theorem reduction {a : ℕ} (A : Space J (length p m) → ℕ)
    (hA : Good (depth B.g) A)
    (he : ∑ x, A x ≤ volume (a+betaBits) (length p m)) (s : ℕ) :
    ∑ d ∈ B.Active s, ∏ i, A (d i) ≤ volume (a+1) (length p m*s) := by
  exact pay (a:=a) (j:=J) (B:=b) (K:=length p m) (q:=Fintype.card (Chunk J (length p m)))
    (discount B.posJ B.slack.large B.ratio) B.slack.flag he (hA.tensor b s)

theorem count (s : ℕ) :
    (B.Active s).card ≤ volume (saveBits+2) (length p m*s) := by
  have he : ∑ _x : Space J (length p m), (1:ℕ) ≤ volume (saveBits+1+betaBits) (length p m) := by
    rw [sum_const,card_univ,smul_eq_mul,mul_one]
    exact (space_range B.posJ B.slack.large).2
  simpa only [prod_const_one,sum_const,smul_eq_mul,mul_one] using
    B.reduction (fun _ => 1) B.unitCost he s

theorem visible (s : ℕ) :
    ∑ d ∈ B.Active s, (B.pane d).views ≤ volume (viewBits+3) (length p m*s) := by
  have he : ∑ x, (B.book.windows x).views ≤
      volume (viewBits+2+betaBits) (length p m) := by
    simp_rw [B.book.views]
    exact B.toStock.view
  simp_rw [pane,Windows.views_tensor]
  exact B.reduction _ B.viewsCost he s

theorem free (s : ℕ) :
    ∑ d ∈ B.Active s, (B.pane d).missing ≤ volume (maskBits+4) (length p m*s) := by
  have he : ∑ x, (B.book.windows x).missing ≤
      volume (maskBits+3+betaBits) (length p m) := by
    simp_rw [B.book.missing]
    exact B.hole
  simp_rw [pane,Windows.missing_tensor]
  exact B.reduction _ B.missCost he s

theorem max_batch (d : Fin s → Space J (length p m)) (q : Windows.Tag B.book.windows d) :
    Fintype.card (Windows.Masks B.book.windows d q) ≤ volume highBits (length p m*s) := by
  rw [←volume_pow]
  exact Windows.masks_le B.book.windows d
    (B.book.free_limit (a:=highBits*length p m) fun t => (B.masks t).le) q

theorem restore {C : Type} [AddCommGroup C] (hs : 0 < s)
    (D : Cells (Fin s → H p m) (Fin s → E p m) (Fin s → U p m) C)
    (T : Shifts (Fin s → H p m) (Fin s → E p m) (Fin s → U p m) C)
    (z : Site (Fin s → H p m) (Fin s → E p m)) (y : Fin s → H p m) :
    let x := D.request T z y
    let v := D.vector T (D.field T x)
    (B.book.encoding.blocks s).names.folded B.g (b*s) v x -
      (∑ d ∈ B.Active s, Names.gain B.g (b*s) d * (B.pane d).ledger D T x) = D.raw z y :=
  D.dictionary_recovery T (B.book.encoding.blocks s) B.g (Windows.tensor B.book.windows) (Nat.mul_pos B.posb hs) z y

end Certificate
end BOne.Seven
