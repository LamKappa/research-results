import Word3.RankRun
import Word3.Readback

/-!
Connect the prime-field argument to the original shifted signed inputs
and the residue vectors used by the terminal readback.
-/

namespace Word3.Rank
open Finset Carry Grouped Accounting Cell
variable {p d b m n κ g h l k : ℕ} [hp : Fact p.Prime] {x : Instance}

def reduce (p : ℕ) (x : Word3.Zero.Digits d) : Dig p d := fun i => ↑(x i)
def representativeVec (x : Dig p d) : Word3.Zero.Digits d := fun i => ↑(x i).val

def signedData (p : ℕ) (x : Instance) (b m : ℕ) (q : Pattern d) : Data ℤ p (d+1) where
  left := keys x.A
  right := keys x.B
  target := keys x.C
  x a := reduce p (src d b m a)
  y a := reduce p (src d b m a)
  z c := reduce p (tgt b m c q)

omit hp in
theorem signed_sizes (hx : Admissible x n κ g) (q : Pattern d) :
    (signedData p x b m q).Sizes n :=
  ⟨(card_keys _).trans hx.lengthA,(card_keys _).trans hx.lengthB,(card_keys _).trans hx.lengthC⟩

private theorem digits_unique {u v : ℕ} (hu : u < b^(d+1)) (hv : v < b^(d+1))
    (hd : ∀ i : Fin (d+1), digit b u i.val = digit b v i.val) : u = v := by
  have back (j : ℕ) : u / b^(d+1-j) = v / b^(d+1-j) := by
    induction j with
    | zero => simp [Nat.div_eq_of_lt hu,Nat.div_eq_of_lt hv]
    | succ j ih =>
      by_cases hj : j ≤ d
      · have h : d+1-j = d+1-(j+1)+1 := by omega
        rw [h] at ih
        rw [← peel b u (d+1-(j+1)), ← peel b v (d+1-(j+1)),ih]
        exact congrArg (· + b * (v / b^(d+1-(j+1)+1))) (hd ⟨d+1-(j+1),by omega⟩)
      · rwa [show d+1-(j+1) = d+1-j by omega]
  simpa using back (d+1)

private theorem same_digit {u v i : ℕ} (hb : 0 < b) (hlt : b < p)
    (he : (digit b u i : ZMod p) = ↑(digit b v i)) :
    digit b u i = digit b v i := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((digit_lt hb u i).trans hlt),
    Nat.mod_eq_of_lt ((digit_lt hb v i).trans hlt)] at he
  exact he

private theorem source_inj {V : Fin l → ℤ} (hv : ∀ i, (V i).natAbs ≤ m)
    (hb : 0 < b) (hlt : b < p) (hd : 4*m < b^(d+1)) :
    Set.InjOn (fun a => reduce p (src d b m a)) ↑(keys V) := by
  intro a ha a' ha' he
  obtain ⟨i,rfl⟩ := mem_keys.mp ha
  obtain ⟨j,rfl⟩ := mem_keys.mp ha'
  have hi := shifted_bound (hv i)
  have hj := shifted_bound (hv j)
  have hh : shifted m (V i) = shifted m (V j) := by
    apply digits_unique (b := b) (d := d) (by omega) (by omega)
    intro u
    apply same_digit hb hlt
    simpa [reduce,src] using congrFun he u
  have hi' := shifted_eq (hv i)
  have hj' := shifted_eq (hv j)
  omega

private theorem target_inj {V : Fin l → ℤ} (hv : ∀ i, (V i).natAbs ≤ m)
    (hb : 0 < b) (hlt : b < p) (hd : 4*m < b^(d+1)) (q : Pattern d) :
    Set.InjOn (fun c => reduce p (tgt b m c q)) ↑(keys V) := by
  intro c hc c' hc' he
  obtain ⟨i,rfl⟩ := mem_keys.mp hc
  obtain ⟨j,rfl⟩ := mem_keys.mp hc'
  have hs (r : Fin l) : (V r).natAbs ≤ 2*m := (hv r).trans (by omega)
  have hi := shifted_bound (hs i)
  have hj := shifted_bound (hs j)
  have hh : shifted (2*m) (V i) = shifted (2*m) (V j) := by
    apply digits_unique (b := b) (d := d) (by omega) (by omega)
    intro u
    apply same_digit hb hlt
    simpa [reduce,tgt] using congrFun he u
  have hi' := shifted_eq (hs i)
  have hj' := shifted_eq (hs j)
  omega

theorem signed_valid (hx : Admissible x n κ g) (hb : 0 < b) (hlt : b < p)
    (hd : 4*n^κ < b^(d+1)) (q : Pattern d) :
    (signedData p x b (n^κ) q).Valid :=
  ⟨source_inj hx.valuesA hb hlt hd, source_inj hx.valuesB hb hlt hd,
    target_inj hx.valuesC hb hlt hd q⟩

theorem signed_error (x : Instance) (b m : ℕ) (q : Pattern d) (c : ℤ) (r : Pair) :
    let D := signedData p x b m q
    residual D.x D.y (D.z c) r = reduce p (err b m c q r) := by
  funext i
  simp [residual,signedData,reduce,err,Word3.Zero.discrepancy,Word3.Zero.errors]

theorem signed_residue (x : Instance) (b m : ℕ) (q : Pattern d) (c : ℤ) (r : Pair) :
    let D := signedData p x b m q
    Word3.Zero.residues p (err b m c q r) =
      representativeVec (residual D.x D.y (D.z c) r) := by
  dsimp only
  rw [signed_error]
  funext i
  exact (ZMod.val_intCast _).symm
end Word3.Rank
