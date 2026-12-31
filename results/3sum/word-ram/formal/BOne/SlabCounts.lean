import BOne.Tiling

/-! Exact loop cardinalities with the integer choice of suffix length.
The stored output queries contain a site and one high coordinate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
namespace BOne.Seven
open Binary

abbrev XCount (p m s : ℕ) [Fact p.Prime] := Fintype.card (Fin s → Ax (H p m) (E p m) (U p m))
abbrev QueryCount (p m s : ℕ) [Fact p.Prime] :=
  Fintype.card (Fin s → Site (H p m) (E p m) × H p m)
abbrev FCount (p m s : ℕ) :=
  Fintype.card (Fin s → Fin (tailBits*m) → Fin (Word3.Transform.width p))

theorem site_size (p m s : ℕ) [Fact p.Prime] :
    XCount p m s ≤ volume shortBits (length p m*s) := Certificate.input_bound

theorem query_size (p m s : ℕ) [Fact p.Prime] :
    QueryCount p m s ≤ volume memBits (length p m*s) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) p
  simp only [QueryCount,Site,H,E,Dg,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    ←pow_add,←pow_mul]
  apply (Nat.pow_le_pow_left h _).trans_eq
  rw [←pow_mul,volume,length,digits]
  congr 1
  unfold highBits siteBits memBits
  ring

theorem frequency_size {p : ℕ} [Fact p.Prime] (hp : tailBits ≤ digits p) (m s : ℕ) :
    FCount p m s ≤ volume (tailBits+1) (length p m*s) := by
  unfold FCount
  simp only [Fintype.card_fun,Fintype.card_fin,←pow_mul]
  exact (freq_range hp).2

def rankBase (p m J u : ℕ) := volume rankBits (length p m*J)^u
def leads (p m J u n : ℕ) := rankBase p m J u ^ prefixGroups n
def rest (p m J u n : ℕ) := rankBase p m J u ^ suffixGroups n

theorem tile {p : ℕ} [Fact p.Prime] (hp : tailBits ≤ digits p) (m J u n : ℕ) :
    let s := depth J u n
    let k := length p m * s
    let x := XCount p m s
    let z := QueryCount p m s
    let f := FCount p m s
    let a := leads p m J u n
    let c := rest p m J u n
    c*f ≤ volume (memBits+1) k ∧
    a*(c*f) ≤ volume (timeBits+1) k ∧
    a*x*f ≤ volume (timeBits+1) k ∧
    a*z ≤ volume timeBits k ∧ x ≤ c := by
  exact batch_counts (batch_exponent prefixBits (length p m) J u n)
    (batch_exponent suffixBits (length p m) J u n) (frequency_size hp m _)
    (site_size p m _) (query_size p m _)

end BOne.Seven
