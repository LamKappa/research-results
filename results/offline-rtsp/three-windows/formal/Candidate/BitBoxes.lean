import Candidate.StaticMachine
import Candidate.PriceUses
namespace OnlineRTSP.Bit
open Stack Polytope

variable {I J : Type} {n : I → Nat} {s : I → Expr} {D : I → Type}
    [cd : ∀ i, Codec (D i)]
    {vs l : ∀ i, List (D i)} {x : ∀ i, Vec (D i)}
    {B K H R Z : I → Nat} {eps : I → Rat} {w : ∀ i, D i → Nat} {u : ∀ i, D i}
    {plane : ∀ i, Plane (D i)} {sep : ∀ i, SelectRule (D i)}


theorem digits_pow (a k : Nat) : digits (a^k) ≤ 1+k*digits a := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    have := digits_prod (a^k) a
    rw [Nat.pow_succ,Nat.succ_mul];omega

theorem times_pow (a k : Nat) : repeatN (fun x => x*a) 1 k=a^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatN,ih,Nat.pow_succ]

theorem Unary.power (fuel : Unary n s K) (a : Ready n s B) :
    Ready n s (fun i => B i ^ K i) := by
  have size := ((Bounded.const n 4).times
    ((Bounded.const n 1).plus (fuel.bound.times a.digits))).plus (Bounded.const _ 1)
  have val : Calc n s (fun i => repeatN (fun x => x*B i) 1 (K i)) := by
    apply fuel.loop (a.const 1).calc size
    · intro i k h
      rw [times_pow]
      exact Nat.le_trans (width_nat _).2
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans (digits_pow ..)
          (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ h)))) (Nat.le_refl _))
    · intro J z p k _ ctx v
      exact (v.use.mul (a.pull p ctx)).calc
  exact val.use.same (fun _ => times_pow ..)

theorem Unary.gridBound (dim : Unary n s K) (h : Ready n s H) :
    Ready n s (fun i => Polytope.gridBound (K i) (H i)) :=
  dim.power ((dim.value.mul h).add (h.const 1))

theorem Unary.separation (dim : Unary n s K) (h : Ready n s H) :
    Ready n s (fun i => separationUnit (K i) (H i)) := by
  have e := (dim.plus (v:=fun _ => 1) (h.const [()])).gridBound h
  exact (h.const 1).ratDiv ((h.const 2).ratMul e.ofNat)

theorem Unary.tol (dim : Unary n s K) (h : Ready n s H) :
    Ready n s (fun i => tolerance (K i) (H i)) :=
  (dim.separation h).ratDiv ((h.const 2).ratMul
    ((dim.value.ofNat.ratMul h.ofNat).ratAdd (h.const 1)))

theorem Ready.grid (a : Ready n s K) : Ready n s (fun i => Polytope.grid (K i)) :=
  (a.mul a).add (a.const 1)

def storePlane {X : Type} (vs : List X) (p : Plane X) := (Stored.save vs p.normal,p.limit)

def SelectTime (n : I → Nat) (s : I → Expr) (vs : ∀ i, List (D i)) (sep : ∀ i, SelectRule (D i)) :=
  ∀ ⦃J : Type⦄ ⦃z : J → Expr⦄ (p : J → I) (eps : J → Rat) (x : ∀ j, Vec (D (p j))),
    Ready (fun j => n (p j)) z (fun j => s (p j)) →
    Ready (fun j => n (p j)) z eps →
    Apply (fun j => n (p j)) z x →
    Calc (fun j => n (p j)) z (fun j =>
      (sep (p j) (eps j) (x j)).map (storePlane (vs (p j))))

theorem SelectTime.pull (q : SelectTime n s vs sep) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    SelectTime (fun j => n (p j)) z (fun j => vs (p j)) (fun j => sep (p j)) :=
  fun ⦃_ _⦄ f e x a => q (fun j => p (f j)) e x (ctx.pull f a)

theorem Calc.budgetRow (h : Calc n s vs) (cost : Apply n s w)
    (g : Ready n s R) (p : Ready n s Z) :
    Calc n s (fun i => storePlane (vs i) (priceRow (w i) (R i) (Z i))) := by
  have cf : Apply n s (fun i a => ((R i*w i a:Nat):Int)) := by
    intro J z f x ctx u
    exact ((g.pull f ctx).mul (cost f x ctx u).use).toInt.calc
  exact (h.save cf).pair p.toInt.calc

variable [dd : ∀ i, DecidableEq (D i)] [fd : ∀ i, Faithful (D i)]

theorem Pool.coeffs (h : Pool n s vs) (data : Calc n s (fun i => storePlane (vs i) (plane i))) :
    Apply n s (fun i => normal (plane i)) := by
  have raw := h.lookup (f:=fun i => (plane i).normal) data.fst (data.code.const (0:Int)).calc
  intro J z p a ctx u
  exact (raw p a ctx u).use.ofInt.calc

theorem SelectTime.extra (h : SelectTime n s vs sep) (pool : Pool n s vs)
    (l0 : Calc n s l) (given : Calc n s (fun i => storePlane (vs i) (plane i))) :
    SelectTime n s vs (fun i => withPlane (l i) (plane i) (sep i)) := by
  intro J z p e x ctx epsilon data
  have val := (l0.pull p ctx).dot ((pool.coeffs given).pull p ctx) data
  have limit := (given.snd.use.pull p ctx).ofInt.ratAdd epsilon
  have other := h p e x ctx epsilon data
  apply (Calc.ifThen (limit.ratLt val) (given.pull p ctx).some other).same
  intro j
  simp only [withPlane,decide_eq_true_eq]
  rw [apply_ite (Option.map (storePlane _))];rfl

end OnlineRTSP.Bit
