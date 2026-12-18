import RP.Ticket.Lift
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I] [QCode I]
  {A S T : Finset I} {F : Fam I} {f : I → ℚ} {k d : ℕ}

def width : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,d => let h := width k (4*d)
             level (k+1) (4*d) + h + h

/-- A fully deterministic weighted menu. Both recursive calls refer to
supports before discarding any coordinates at this level. -/
def weighted (A : Finset I) (f : I → ℚ) : ℕ → ℕ → Fam I → Selection I
 | 0,_,_ => ⟨A,fun _ => ∅⟩
 | k+1,d,F =>
    let z := screen A F (k+1) (4*d) f
    let t := weighted A f k (4*d) (z.cores k)
    let u := weighted A f k (4*d) (z.right F k)
    merge z F k t u

theorem weighted_correct (hb : bounded F k) (A : Finset I) (f : I → ℚ) (d : ℕ) :
    Useful A F (weighted A f k d F) (width k d) := by
  induction k generalizing F d with
  | zero =>
    refine ⟨Subset.rfl,fun _ _ => le_rfl,?_,?_⟩
    · simp [weighted]
    intro M _ g _ _ X hX
    simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero (hb _ hX))]
  | succ k ih =>
    let z := screen A F (k+1) (4*d) f
    rw [weighted,width]
    exact useful_merge hb (staged hb A (4*d) f)
      (ih (z.small k) (4*d)) (ih (Stage.smaller hb) (4*d))

def lost (A : Finset I) (f : I → ℚ) (S : Finset I) :=
  ∑ i ∈ A \ S,f i

omit [QCode I] in
theorem lost_inter (hf : ∀ i ∈ A, 0 ≤ f i) (S T : Finset I) :
    lost A f (S ∩ T) ≤ lost A f S + lost A f T := by
  have he : A \ (S ∩ T) = (A \ S) ∪ (A \ T) := by
    ext i; simp only [mem_sdiff,mem_union,mem_inter];tauto
  unfold lost
  rw [he,← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg
    fun i hi => hf _ (mem_sdiff.mp (mem_inter.mp hi).1).1)

theorem weighted_price (hf : ∀ i ∈ A, 0 ≤ f i) (hd : 0<d) (hb : bounded F k) :
    lost A f (weighted A f k d F).kept ≤ frac d * ∑ i ∈ A,f i := by
  induction k generalizing d F with
  | zero =>
    simpa [lost,weighted] using mul_nonneg (frac_nn d) (sum_nonneg hf)
  | succ k ih =>
    let z := screen A F (k+1) (4*d) f
    let t := weighted A f k (4*d) (z.cores k)
    let u := weighted A f k (4*d) (z.right F k)
    have hd' : 0 < 4*d := by omega
    have he : frac (4*d)+frac (4*d)+frac (4*d)+frac (4*d)=frac d := by
      unfold frac
      push_cast
      field_simp
      ring
    rw [weighted]
    change lost A f (z.held ∩ t.kept ∩ u.kept) ≤ _
    refine (lost_inter hf _ _).trans (le_trans
      (add_le_add (lost_inter hf _ _) le_rfl) ?_)
    exact (add_le_add (add_le_add (screen_loss hb hd' hf) (ih hd' (z.small k)))
      (ih hd' (Stage.smaller (z:=z) hb))).trans_eq (by rw [← add_mul,← add_mul,he])

end Tickets
