import StaticCore.BudgetSteps

namespace OnlineRTSP.Polytope

variable {I : Type}
abbrev Separator (I : Type) := Vec I → Option (Vec I)

/-- No denials of feasibility without a cut. A positive norm bound fixes
    the normal's scale. The algorithm does not require the feasible set. -/
structure Separates (l : List I) (F : Vec I → Prop) (query : Separator I) : Prop where
  accept : ∀ z, query z=none → F z
  reject : ∀ z v, query z=some v → supports l F v z ∧ 1 ≤ norm l v

def safeDirection (l : List I) (A : Matrix I) (h : Vec I) (k r : Rat) :=
  l.all (fun i => decide (mag (h i) ≤ A i i+1+k*r))

def cutStep (l : List I) (r : Rat) (a : Ellipsoid I) (v : Vec I) : Option (Ellipsoid I) :=
  let S := quad l a.shape v
  if r*r ≤ S then
    let k := pace l.length
    let h := axis l a.shape v (rootScale r S) (k*r)
    if safeDirection l a.shape h k r then some (advance a k h) else none
  else none

def iterate (l : List I) (r : Rat) (query : Separator I) : Nat → Ellipsoid I → Option (Vec I)
  | 0,_ => none
  | n+1,a =>
    match query a.center with
    | none => some a.center
    | some v => (cutStep l r a v).bind (iterate l r query n)

def solve [DecidableEq I] (l : List I) (r B : Rat) (query : Separator I) :=
  iterate l r query (attempts l.length B r) (initial I l.length B)

variable {l : List I} {F : Vec I → Prop} {query : Separator I}
    {r B : Rat} {a : Ellipsoid I} {v : Vec I}

theorem honest (h : Separates l F query) {n : Nat} {x : Vec I}
    (e : iterate l r query n a = some x) : F x := by
  induction n generalizing a with
  | zero => contradiction
  | succ n ih =>
    rw [iterate] at e
    cases b : query a.center with
    | none =>
      rw [b] at e
      obtain rfl := Option.some.inj e
      exact h.accept _ b
    | some z =>
      rw [b] at e
      change (cutStep l r a z).bind _=some x at e
      cases c : cutStep l r a z with
      | none => rw [c] at e;contradiction
      | some w => rw [c] at e;exact ih e

variable [DecidableEq I]

theorem bounded_change (nd : l.Nodup) (pr : 0 < r) (sym : symmetric a.shape)
    (big : thick l r a.shape) (ok : rootBand (quad l a.shape v) B)
    {k : Rat} (kp : 0 < k) :
    safeDirection l a.shape (axis l a.shape v B (k*r)) k r=true := by
  rw [safeDirection,List.all_eq_true]
  intro i m
  have pos := pos_pivot nd m pr big
  have eq : quad l a.shape (unit i)=a.shape i i := by
    rw [quad,form,unit_dot nd m,mv,dot_swap,unit_dot nd m]
  have h := covariance_sq sym (thick_psd big) (unit i) v
  rw [eq,form,unit_dot nd m] at h
  have t := divide_off ok.1 (Rat.le_of_lt pos.2) ok.2.1 h
  have le : mag (mv l a.shape v i/B) ≤ a.shape i i+1 := by
    have p := psquare (a.shape i i)
    apply root_order (by grind)
    rw [mag_eq];grind
  have w := snap_error (Rat.mul_pos kp pr) (mv l a.shape v i/B)
  apply decide_eq_true
  unfold axis
  unfold mag at le w ⊢
  grind

theorem feasible_step (positive : 0 < l.length) (nd : l.Nodup)
    (pr : 0 < r) (room : completeBox l r F)
    (sym : symmetric a.shape) (encl : Encloses l a F)
    (cut : supports l F v a.center) (scaled : 1 ≤ norm l v) :
    ∃ b, cutStep l r a v=some b ∧ symmetric b.shape ∧ Encloses l b F ∧
      det l b.shape ≤ decay l.length*det l a.shape := by
  have big := robust (Rat.le_of_lt pr) room encl
  have nr := direction_large pr big scaled
  have lt := Rat.mul_pos pr pr
  have p := sqrt_bound pr nr
  obtain ⟨k,b,_⟩ := pace_bounds l.length
  have endRange := bounded_change nd pr sym big p k
  obtain ⟨sa,inside⟩ := update_safe pr k b sym encl room cut p
  have new := robust (Rat.le_of_lt pr) room inside
  have red := progress_det nd positive pr sym big (show 0 < quad l a.shape v by grind) p new
  refine ⟨_,?_,sa,inside,red⟩
  simp only [cutStep,nr,endRange,ite_true,update]

theorem after_failure (nd : l.Nodup) (positive : 0 < l.length) (pr : 0 < r)
    (room : completeBox l r F) (sep : Separates l F query)
    (sym : symmetric a.shape) (inside : Encloses l a F)
    {n : Nat} (failure : iterate l r query n a=none) :
    (r*r)^l.length ≤ (decay l.length)^n * det l a.shape := by
  induction n generalizing a with
  | zero =>
    rw [Rat.pow_zero,Rat.one_mul]
    exact determinant_min nd pr sym (robust (Rat.le_of_lt pr) room inside)
  | succ n ih =>
    rw [iterate] at failure
    cases e : query a.center with
    | none => rw [e] at failure;contradiction
    | some u =>
      obtain ⟨cut,big⟩ := sep.reject _ _ e
      obtain ⟨b,x,s,h,d⟩ := feasible_step positive nd pr room sym inside cut big
      rw [e] at failure
      change (cutStep l r a u).bind _=none at failure
      rw [x,Option.bind_some] at failure
      rw [Rat.pow_succ,Rat.mul_assoc]
      exact Rat.le_trans (ih s h failure) (Rat.mul_le_mul_of_nonneg_left d
        (Rat.pow_nonneg (Rat.le_of_lt (decay_range _).1)))

/-- Sound on every input. Complete whenever the bounded feasible region
    contains a rational box of the declared radius. -/
theorem weak_feasibility (nd : l.Nodup) (positive : 0 < l.length) (pr : 0 < r)
    (sep : Separates l F query) (bound : ∀ x, F x → ∀ i ∈ l, mag (x i) ≤ B) :
    (∀ x, solve l r B query=some x → F x) ∧
    (completeBox l r F → ∃ x, solve l r B query=some x) := by
  refine ⟨fun _ p => honest sep p,?_⟩
  intro room
  cases e : solve l r B query with
  | some v => exact ⟨v,rfl⟩
  | none =>
    have t := after_failure nd positive pr room sep (scalar_symm _)
      (a:=initial I l.length B) (fun x k => initial_contains nd (bound x k)) e
    rw [start_det nd] at t
    have s := iteration_cap positive B pr
    exact False.elim ((Rat.not_lt.mpr t) s)

end OnlineRTSP.Polytope
