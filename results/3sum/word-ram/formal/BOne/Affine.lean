import BOne.FrontScan

/-! Convert the chosen menu entries to an actual affine recolouring
on the site group. This part does not require linearity of any input
colour table. -/
noncomputable section
set_option autoImplicit false
namespace BOne.Menu
open Word3.Rank
variable {p d n : ℕ} [Fact p.Prime]
variable {M Z U : Type} [AddCommGroup Z] [AddCommGroup U]

def tests (e : Z ≃+ Dig p d) (f : M → Row p (d+1)) (m : M) (z : Z) : ZMod p :=
  f m (homogenize (e z))

theorem tests_uniform [Fintype M] (e : Z ≃+ Dig p d) {f : M → Row p (d+1)}
    {K : ℕ} (hf : Balanced f K) (hK : 2 ≤ K) :
    Uniform (tests e f) := affine e.toEquiv.toEmbedding hf hK

def values (ell : U ≃+ Dig p n) (f : M → Z → ZMod p) (r : Fin n → M) (z : Z) : U :=
  ell.symm (fun i => f (r i) z)

theorem map_pair (x y : Dig p d) :
    homogenize (x+y) + homogenize (0 : Dig p d) = homogenize x + homogenize y := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp [homogenize]

theorem affine_law (e : Z ≃+ Dig p d) (ell : U ≃+ Dig p n) (f : M → Row p (d+1))
    (r : Fin n → M) (z z' : Z) :
    values ell (tests e f) r (z+z') + values ell (tests e f) r 0 =
      values ell (tests e f) r z + values ell (tests e f) r z' := by
  apply ell.injective
  simp only [map_add,values,AddEquiv.apply_symm_apply]
  funext i
  simp only [Pi.add_apply,tests,map_zero,map_add]
  rw [←map_add (f (r i)),map_pair,map_add]

def linear (e : Z ≃+ Dig p d) (ell : U ≃+ Dig p n) (f : M → Row p (d+1))
    (r : Fin n → M) : Z →+ U where
  toFun z := values ell (tests e f) r z - values ell (tests e f) r 0
  map_zero' := sub_self _
  map_add' x y := by
    have h := eq_sub_of_add_eq (affine_law e ell f r x y)
    rw [h];abel

theorem eval_affine (e : Z ≃+ Dig p d) (ell : U ≃+ Dig p n) (f : M → Row p (d+1))
    (r : Fin n → M) (z : Z) :
    linear e ell f r z + values ell (tests e f) r 0 = values ell (tests e f) r z :=
  sub_add_cancel _ _

omit [AddCommGroup Z] in
theorem all (ell : U ≃+ Dig p n) (f : M → Z → ZMod p) (r : Fin n → M) (z : Z) (u : U) :
    Front.matchesTo f r n z (ell u) ↔ values ell f r z = u := by
  constructor
  · intro h
    exact ell.symm_apply_eq.mpr (funext fun i => h _ i.isLt)
  · intro h i _
    exact congrFun (ell.symm_apply_eq.mp h) i

end BOne.Menu
