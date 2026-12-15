import Evidence.Dispatch
namespace Evidence.Band
open RealT4 RealT4.AP MinPlus
noncomputable section

/-- A selector is charged even when its output is zero.
Each transform fee applies to a whole finite dataflow pass. -/
def Priced (T : Factory) : Prop :=
  ∀ p [_hp : Fact p.Prime], ∀ g : ZMod p, ∀ u : ℕ, p ≤ 2^(u+2) →
    (T p g).span ≤ 1024*(u+5)+4 ∧ (T p g).fee ≤ 10^15*p*(u+7)^22

def cellLimit (u : ℕ) := 10^24*(u+10)^6
def perPage (n u : ℕ) := 10^28*n*(u+10)^22

theorem visit_le {u b : ℕ} (hb : b ≤ 3000*(u+10)^2) : visit u b ≤ cellLimit u := by
  have hn : u+b+10 ≤ 4000*(u+10)^2 := by nlinarith
  unfold visit cellLimit
  calc
    _ ≤ (4096*(4000*(u+10)^2))^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hn) _
    _ = 4398046511104000000000*(u+10)^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem pagescan {n r D s : ℕ} (hn : 1≤n) (hd : 0<D) (hD : D≤n)
    (hr : r=n/D) (hs : s≤4*r) : scans n (4*n) n D s ≤ 100*n := by
  have hx := Nat.mul_le_mul_right D hs
  have hi : r*D ≤ n := hr ▸ Nat.div_mul_le_self n D
  have ht := Nat.le_mul_of_pos_right s hd
  unfold scans
  nlinarith only [hn,hD,hx,hi,ht]

theorem setupprice {n r u : ℕ} (hr : 0<r) (hn : r≤n) (hu : n≤2^u) :
    (PrimeSetup.run r).cost ≤ 10^12*n*(u+10)^22 := by
  have he : bits r ≤ u+10 := by
    have h := (Nat.log2_lt hr.ne').mpr ((hn.trans hu).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self u)))
    unfold bits; omega
  have hp : bits r^5 ≤ (u+10)^22 :=
    (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact (PrimeSetup.cost hr).trans (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hn) hp)

theorem transformprice {p n D u fee : ℕ} (hd : 0<D) (hp : p ≤ 4*(n/D))
    (hc : fee ≤ 10^15*p*(u+7)^22) :
    (D+1+D)*fee ≤ 12*10^15*n*(u+10)^22 := by
  have hd' : (D+1+D)*p ≤ 12*n := by
    have hl := Nat.mul_le_mul (show D+1+D ≤ 3*D by omega) hp
    nlinarith only [hl,Nat.div_mul_le_self n D]
  calc
    _ ≤ (D+1+D)*(10^15*p*(u+7)^22) := Nat.mul_le_mul_left _ hc
    _ = 10^15*((D+1+D)*p)*(u+7)^22 := by ring
    _ ≤ 10^15*(12*n)*(u+10)^22 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hd')
      (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

end
end Evidence.Band
