import RealT4.Hardware
import RealT4.ProductPrice
import RealT4.Expectation

/-! Lemma P returns a materialized list of lists in memory. Its resource
bound includes loading, all cells of the result and auxiliary storage. -/
noncomputable section
namespace RealT4.Ram
open Machine Machine.Phys AP

private theorem shortP (fixed u : ℕ) :
    wordBits u + fixed + 16 ≤ (46+fixed)*(u+1) := by
  rw [Nat.mul_succ,Nat.add_mul,wordBits]
  omega

/-- One invocation with the caller's integer records and scale. The
program returns an address. The specification reads the stored product
in request order, and within each row in bucket order. -/
def Prescribed (a : Block) : Prop :=
  Hardware ∧ ∃ c w : ℕ, ∀ (u K : ℕ) (X : List Left) (Y : List Right)
    (Q : List Ask) (δ : ℝ), RawOK u K X Y Q → 0 < δ →
    let data := ((u,K,δ),Q,Y,X)
    let d := pack data
    let v := start multiply data
    let M := 2^wordBits u
    let B := scaleCost u X.length Y.length Q.length K
    let t := duration a d
    Ports.Standard ((ℕ × ℕ × ℝ) × List Ask × List Right × List Left) ∧
    Invoke M a d v t ∧ At v.heap v.ptr (pack (product u K X Y Q)) ∧
    (product u K X Y Q).length = Q.length ∧
    (∀ row ∈ product u K X Y Q, row.length = K) ∧
    (∀ i j : ℕ, ∀ hi : i < Q.length, j < K →
      ((product u K X Y Q)[i]?.bind (fun row => row[j]?)) = some (entry u X Y Q[i] j)) ∧
    Addressable (staticSize a) M t (w*(u+1)) ∧ t ≤ c*B ∧
    ∃ (o : Out) (l k i j : ℕ), Ports.Transfer M d Heap.empty o.heap o.ptr l i ∧
      Steps M (.go a) o.heap o.ptr v.heap v.ptr k j ∧ t = l+k ∧ 4*i ≤ l ∧
      storage d v i j ≤ c*B

theorem lemmaP : Prescribed (compile multiply) := by
  refine ⟨hardware,2000000000,46+staticSize (compile multiply),?_⟩
  intro u K X Y Q δ s pos
  let x := ((u,K,δ),Q,Y,X)
  let v := start multiply x
  let d := pack x
  let t := duration (compile multiply) d
  let B := scaleCost u X.length Y.length Q.length K
  let W := footprint u X.length Y.length Q.length K
  let M := 2^wordBits u
  obtain ⟨atV,sound,tc,hc,hs,cs⟩ := physical s pos
  have fv : Fits M v.heap := ⟨Schedule.widen_heap sound cs.le,hc.trans hs.le⟩
  obtain ⟨r,b⟩ := invoke multiply x fv
  obtain ⟨o,l,k,i,j,q,run,he,hi,sp⟩ := storage_bound r
  obtain ⟨len,rows,entries⟩ := product_spec u K X Y Q
  have ht : t ≤ 512*W := b.trans (Nat.mul_le_mul_left _ tc)
  have hw : W ≤ 300032*B := priceProduct _ _ _ _ _ s.kp
  have hm : t ≤ 512*M := ht.trans (Nat.mul_le_mul_left _ hs.le)
  have e := reserve (staticSize (compile multiply)) _ _ _ (le_refl M) hm
  refine ⟨inferInstance,r,atV,len,rows,entries,
    lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (shortP _ _)),?_,
    o,l,k,i,j,q,run,he,hi,?_⟩
  · exact (ht.trans (Nat.mul_le_mul_left _ hw)).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide))
  · have lo : 1 ≤ W := (product_pos s pos).trans tc
    change v.heap.next ≤ W at hc
    change storage d v i j ≤ 12*t+4*v.heap.next+64 at sp
    change storage d v i j ≤ 2000000000*B
    omega

end RealT4.Ram
