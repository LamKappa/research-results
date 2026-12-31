import DD.Quad.Table
import DD.Correlation
namespace DD.Four
open DD.Clock DD.Price Finset
noncomputable section
variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V} {x : ι → ℝ}
    {A B C : Finset V} {a b c d : V} {t : ℝ}

/-- Disjointness from two sets is their conjunction, even with overlapping clocks. -/
theorem combine (h : Cover J G x A) (ht : 0 ≤ t) (B C : Finset V) :
    avg J G x t A (clear B) * avg J G x t A (clear C) ≤ avg J G x t A (clear (B ∪ C)) := by
  have u := associated_down (G:=G) (A:=A) h.nonneg ht (clear_anti B) (clear_anti C)
  have eq : (fun S => clear B S * clear C S) = clear (B ∪ C) := by
    funext S
    by_cases g : Disjoint B S <;> by_cases m : Disjoint C S <;>
      simp [clear,disjoint_union_left,g,m]
  rwa [eq] at u

theorem pair_clear (h : Cover J G x A) (ha : a ∈ A) (hb : b ∈ A) (t : ℝ) :
    avg J G x t A (clear {a,b}) = q t^2 + excess J G x t a b := by
  have e : clear {a,b} = fun S => (1:ℝ) - missed a S - missed b S + missed a S * missed b S := by
    funext S
    by_cases g : a ∈ S <;> by_cases k : b ∈ S <;>
      norm_num [clear,missed,g,k,disjoint_insert_left]
  rw [e,avg_add,avg_sub,avg_sub,avg_const,mean_miss h ha,mean_miss h hb,joint_miss ha hb]
  unfold excess q p;ring

theorem pair_again (h : Cover J G x A) (ha : a ∈ A) (hb : b ∈ A) (t : ℝ) :
    sigma J G x {a,b} * (t*decay 2 t) ≤ excess J G x t a b := by
  unfold excess
  rw [mu_pair h ha hb]
  have p2 : (decay 1 t)^2 = decay 2 t := by rw [pow_two,←decay_add]; norm_num
  rw [p2]
  linarith only [tangent 2 (2-sigma J G x {a,b}) t]

theorem pair_event (h : Cover J G x A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (ht : 0 ≤ t) :
    (sigma J G x {a,b} + sigma J G x {c,d}) * (q t^2 * (t*decay 2 t)) ≤
      avg J G x t A (clear ({a,b} ∪ {c,d})) - q t^4 := by
  have e := combine h ht {a,b} {c,d}
  rw [pair_clear h ha hb,pair_clear h hc hd] at e
  have m := mul_nonneg (excess_nn h ht ha hb) (excess_nn h ht hc hd)
  have u := mul_le_mul_of_nonneg_left
    (add_le_add (pair_again h ha hb t) (pair_again h hc hd t)) (sq_nonneg (q t))
  linarith only [e,m,u]

theorem pair_moment (r : Row) (g : r.Good) :
    Area 0 cut (fun t => decay r.j t * (q t^2 * (t*decay 2 t)))
      (Price.G (2+r.j)-2*Price.G (3+r.j)+Price.G (4+r.j)) := by
  have a := G_formula (by linarith [g.j0] : 0 < 2+r.j)
  have b := G_formula (by linarith [g.j0] : 0 < 3+r.j)
  have c := G_formula (by linarith [g.j0] : 0 < 4+r.j)
  convert (a.sub (b.scale 2)).add c using 1
  funext t
  have e3 : decay 3 t = decay 2 t * decay 1 t := by
    rw [← decay_add];norm_num
  have e4 : decay 4 t = decay 2 t * decay 1 t * decay 1 t := by
    rw [← decay_add,← decay_add];norm_num
  rw [decay_add 2,decay_add 3,decay_add 4,e3,e4,q,p]
  ring
end
end DD.Four
