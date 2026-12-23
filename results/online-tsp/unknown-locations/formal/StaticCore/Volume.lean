import StaticCore.DualEnergy
namespace OnlineRTSP.Polytope
variable {I : Type}

set_option maxHeartbeats 650000 in
theorem pivot_change {p d : Rat} (hp : 0 < p) (hd : 0 < d)
    (a b u v g h k t : Rat) (diag : d=a*p-b*t*t) :
    1*(a*u-b*g*h)-1/d*(a*v-b*t*g)*(a*k-b*t*h) =
    a*(1*u-1/p*v*k)-(b*a*p/d)*(g-t/p*v)*(h-t/p*k) := by
  have d1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have d2 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hd)
  simp only [Rat.div_def]
  grind

theorem schur_adjust {q : Matrix I} {a b : Rat} {h : Vec I} {i : I}
    (hp : 0 < q i i) (hd : 0 < adjust q a b h i i) :
    schur i (adjust q a b h)=
    adjust (schur i q) a (b*a*q i i/(adjust q a b h i i)) (rest i q h) := by
  funext j k
  exact pivot_change hp hd a b (q j k) (q i j) (h j) (h k) (q i k) (h i) rfl

theorem coeff_change {p d : Rat} (hp : 0 < p) (hd : 0 < d)
    (a b t E : Rat) (diag : d=a*p-b*t*t) :
    d*(a-b*a*p/d*E) = a*(a-b*(t*t/p+E))*p := by
  have d1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have d2 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hd)
  simp only [Rat.div_def]
  grind

variable [DecidableEq I] {l : List I} {r : Rat}

theorem determinant_rank_one (nd : l.Nodup) (pr : 0 < r) {q : Matrix I} {a b : Rat} {h : Vec I}
    (sym : symmetric q) (old : thick l r q) (new : thick l r (adjust q a b h)) :
    a * det l (adjust q a b h) =
    a^l.length*(a-b*energy l q h)*det l q := by
  induction l generalizing q h b with
  | nil => simp only [det,energy,List.length_nil,Rat.pow_zero];grind
  | cons i l ih =>
    have p := (pos_pivot nd (.head _) pr old).2
    have d := (pos_pivot nd (.head _) pr new).2
    have nxt := thick_tail nd pr (symmetric_adjust sym _ _ _) new
    rw [schur_adjust p d] at nxt
    have eq := ih (List.nodup_cons.mp nd).2 (symmetric_adjust sym _ _ _)
      (thick_tail nd pr sym old) nxt
    have ce := coeff_change p d a b (h i) (energy l (schur i q) (rest i q h)) rfl
    rw [det,det,energy,List.length_cons,Rat.pow_succ,schur_adjust p d]
    let delta := adjust q a b h i i
    let A := schur i q
    let y := rest i q h
    let beta := b*a*q i i/delta
    change a*det l (adjust A a beta y)=a^l.length*(a-beta*energy l A y)*det l A at eq
    change delta*(a-beta*energy l A y)=a*(a-b*(h i*h i/q i i+energy l A y))*q i i at ce
    change a*(delta*det l (adjust A a beta y))=
      a^l.length*a*(a-b*(h i*h i/q i i+energy l A y))*(q i i*det l A)
    calc
      _ = delta*(a*det l (adjust A a beta y)) := by grind
      _ = delta*(a^l.length*(a-beta*energy l A y)*det l A) := by rw [eq]
      _ = a^l.length*(delta*(a-beta*energy l A y))*det l A := by grind
      _ = _ := by rw [ce];grind

theorem updated_energy {a : Ellipsoid I} {v h : Vec I} {k s : Rat}
    (nd : l.Nodup) (pr : 0 < r) (sym : symmetric a.shape)
    (big : thick l r a.shape) (p : 0 < quad l a.shape v)
    (scale : rootBand (quad l a.shape v) s)
    (kp : 0 ≤ k) (b : k ≤ 1/8)
    (round : approximates l a.shape v h s k) :
    1/16 ≤ energy l a.shape h := by
  have t := dual_cauchy nd pr sym big h v
  have e := round v
  change (dot l v h-quad l a.shape v/s)*(dot l v h-quad l a.shape v/s) ≤ _ at e
  have u := inner_large p scale kp b e
  apply Rat.le_of_mul_le_mul_right _ p
  grind

end OnlineRTSP.Polytope
