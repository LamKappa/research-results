import BOne.JoinKeys

/-! All values fit a depth proportional to the number of input
bits in the high grid. The extra binary levels used for enumeration
also fit in this depth. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)

abbrev keyBits := 1000000000
def depth (p m n : ℕ) := keyBits*(Seven.length p m*n)

omit hp in
theorem number_bound {A : Type} [Fintype A] (v : Fin n → A) :
    number v < Fintype.card A^n := (Numbering.vectors (Fintype.equivFin A) n v).isLt

theorem alphabet {a : ℕ} :
    Fintype.card (Binary.Dg p (a*m)) ≤ volume a (Seven.length p m) := by
  unfold Binary.Dg
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  apply (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) p) _).trans_eq
  rw [←pow_mul,volume,Seven.length,digits]
  congr 1
  ring

theorem site_cap (p m n : ℕ) [Fact p.Prime] :
    Fintype.card (PairSite p m n) ≤ volume unit (Seven.length p m*n) := by
  have h := mul_bound (Nat.pow_le_pow_left (alphabet (p:=p) (m:=m) (a:=highBits)) n |>.trans_eq
    (volume_pow ..)) (Nat.pow_le_pow_left (alphabet (p:=p) (m:=m) (a:=siteBits)) n |>.trans_eq
    (volume_pow ..))
  unfold PairSite Site GridHigh GridSite
  rw [Fintype.card_prod]
  simp only [Binary.Dg,Fintype.card_fun,Fintype.card_fin] at h ⊢
  exact h

theorem key_cap (x : Key p m n) : key x < 2^depth p m n := by
  have u := mul_bound (mul_bound (mul_bound
    (alphabet (p:=p) (m:=m) (a:=highBits)) (alphabet (p:=p) (m:=m) (a:=siteBits))) (alphabet (p:=p) (m:=m) (a:=colorBits)))
    (alphabet (p:=p) (m:=m) (a:=tailBits))
  have h : Fintype.card (SmallKey p m) ≤ volume keyBits (Seven.length p m) := by
    unfold SmallKey Ax Site
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
    exact u.trans (volume_mono _ (by decide))
  exact (number_bound (digitsKey x)).trans_le
    ((Nat.pow_le_pow_left h n).trans_eq (volume_pow ..))

theorem diff_cap (x : Certificate.PointAxis p m n) : diff x < 2^depth p m n := by
  have u := mul_bound (mul_bound (mul_bound
    (alphabet (p:=p) (m:=m) (a:=highBits)) (alphabet (p:=p) (m:=m) (a:=siteBits))) (alphabet (p:=p) (m:=m) (a:=colorBits)))
    (alphabet (p:=p) (m:=m) (a:=highBits))
  have h : Fintype.card (DiffKey p m) ≤ volume keyBits (Seven.length p m) := by
    unfold DiffKey Pt
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
    exact u.trans (volume_mono _ (by decide))
  exact (number_bound (points n x)).trans_le
    ((Nat.pow_le_pow_left h n).trans_eq (volume_pow ..))

variable (d : ShiftWord p m J n) (t : Tag p m n)

theorem missing_cap : Fintype.card (Missing T d t) ≤ volume highBits (Seven.length p m*n) := by
  have l (g : GAlphabet p m J) (j : Tags p m) :
      Fintype.card (T.L.Free g j) ≤ volume highBits (Seven.length p m) := by
    rw [T.L.count_free]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    unfold Layout.cross Orbit.crossing
    exact (card_le_card sdiff_subset).trans_eq ((T.L.equal_size g j).symm.trans (T.masks j))
  unfold Missing
  rw [Fintype.card_pi]
  apply (prod_le_prod (fun i _ => l (d i) (t i))).trans_eq
  rw [prod_const,card_univ,Fintype.card_fin,volume_pow]

theorem length_cap : length T d t ≤ level p m n ^ memBits := by
  rw [length_eq,←Plan.budget_eq]
  exact mul_bound (missing_cap T d t) (site_cap p m n)

theorem fits : length T d t ≤ 2^depth p m n := by
  rw [show 2^depth p m n = volume keyBits (Seven.length p m*n) from rfl,
    Plan.budget_eq]
  exact (length_cap T d t).trans (Nat.pow_le_pow_right
    (Nat.pow_pos (by decide : 0 < 2)) (by decide : memBits ≤ keyBits))

end BOne.Join
