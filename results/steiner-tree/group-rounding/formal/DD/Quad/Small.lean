import DD.Quad.Match
import DD.Triad
import DD.Group
namespace DD.Four
open DD.Clock DD.Price Finset
noncomputable section

def arg (v : ℝ) := (5-2*v)/3
def core (v t : ℝ) := 3*(decay (arg v) t-decay 2 t)-(decay (2-v) t-decay 3 t)

theorem core_mono {u v t : ℝ} (le : u ≤ v) (r : v ≤ 1) (ht : 0 ≤ t) :
    core u t ≤ core v t := by
  let k := decay ((v-u)/3) t
  have kn : 0 ≤ k := (decay_pos ..).le
  have hk : k ≤ 1 := decay_le (by linarith) ht
  have z : decay (2-v) t ≤ decay (arg v) t := decreases (by unfold arg;linarith) ht
  have d1 : decay (arg u) t = decay (arg v) t * k^2 := by
    unfold k;rw [pow_two,←decay_add,←decay_add];congr 1;unfold arg;ring
  have d2 : decay (2-u) t = decay (2-v) t * k^3 := by
    unfold k;rw [pow_succ,pow_two,←decay_add,←decay_add,←decay_add];congr 1;ring
  have m : 1-k^3 ≤ 3*(1-k^2) := by
    have e : k^2 ≤ k := by nlinarith
    linarith only [e,hk,mul_nonneg (sq_nonneg (1-k)) (show 0 ≤ k+2 by linarith)]
  have w := mul_le_mul_of_nonneg_right z (show 0 ≤ 1-k^3 by
    have : k^3 ≤ 1 := pow_le_one₀ kn hk
    linarith)
  unfold core
  rw [d1,d2]
  linarith only [w,mul_le_mul_of_nonneg_left m (decay_pos (arg v) t).le]

variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V} {x : ι → ℝ}
    {A : Finset V} {a b c d : V} {t u : ℝ}

theorem rare_triple (h : Twig.Rates J G x A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (small : u ≤ 2-mu J G x {a,b,c}) (ht : 0 ≤ t) :
    core u t ≤ avg J G x t A (clear {a,b,c}) - q t^3 := by
  let v := 2-mu J G x {a,b,c}
  have sub : ({a,b,c} : Finset V) ⊆ A := by simp [insert_subset_iff,ha,hb,hc]
  have h0 : v ≤ 1 := by unfold v; linarith [h.toCover.lower sub (insert_nonempty ..)]
  apply (core_mono small h0 ht).trans
  rw [clear_triple h.toCover ha hb hc]
  have rate := h.rows _ sub (insert_nonempty ..)
  have mass : mu J G x {a,b} + mu J G x {a,c} + mu J G x {b,c} ≤ 3 * arg v := by
    rw [mu_pair h.toCover ha hb,mu_pair h.toCover ha hc,mu_pair h.toCover hb hc]
    have e := triple_count h.toCover ha hb hc
    unfold three at e
    unfold arg v
    linarith only [e,rate]
  have pay := mul_le_mul_of_nonneg_right mass (mul_nonneg ht (decay_pos (arg v) t).le)
  have e : 2-v = mu J G x {a,b,c} := by unfold v;ring
  change core v t ≤ _
  rw [core,e]
  linarith only [pay,tangent (arg v) (mu J G x {a,b}) t,
    tangent (arg v) (mu J G x {a,c}) t,tangent (arg v) (mu J G x {b,c}) t]

theorem single_clear (h : Cover J G x A) (hd : d ∈ A) (t : ℝ) :
    avg J G x t A (clear {d}) = q t := by
  have e : clear {d} = fun S => (1:ℝ) - missed d S := by
    funext S; by_cases m : d ∈ S <;> simp [m,clear,missed]
  rw [e,avg_sub,avg_const,mean_miss h hd]
  rfl

theorem rare_point (h : Twig.Rates J G x A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (small : u ≤ 2-mu J G x {a,b,c}) (ht : 0 ≤ t) :
    q t * core u t ≤ avg J G x t A (clear {a,b,c,d}) - q t^4 := by
  have m := combine h.toCover ht {a,b,c} {d}
  have e : ({a,b,c} ∪ {d} : Finset V) = {a,b,c,d} := by ext;simp
  rw [e,single_clear h.toCover hd] at m
  have v := mul_le_mul_of_nonneg_left (rare_triple h ha hb hc small ht) (q_pos ht)
  linarith only [m,v]

def prism (r : Row) (a : ℝ) := F (a+r.j) - F (a+1+r.j)
def low (r : Row) (v : ℝ) :=
  3*(prism r (arg v)-prism r 2)-(prism r (2-v)-prism r 3)

theorem prism_area (r : Row) (g : r.Good) {b : ℝ} (hb : 0 < b) :
    Area 0 cut (fun t => decay r.j t*(q t*decay b t)) (prism r b) := by
  have j := g.j0
  have y := (F_formula (by linarith : 0 < b+r.j)).sub
    (F_formula (by linarith : 0 < b+1+r.j))
  unfold prism
  convert y using 1
  funext t
  rw [q,p,decay_add b,decay_add (b+1),decay_add b]
  ring

theorem core_area (r : Row) (g : r.Good) (hu : u ≤ 1) :
    Area 0 cut (fun t => decay r.j t*(q t*core u t)) (low r u) := by
  have a := (prism_area r g (by unfold arg; linarith : 0 < arg u)).sub
    (prism_area r g (by norm_num : (0:ℝ)<2))
  have b := (prism_area r g (by linarith : 0 < 2-u)).sub
    (prism_area r g (by norm_num : (0:ℝ)<3))
  unfold low
  convert (a.scale 3).sub b using 1
  funext t
  rw [core];ring
end
end DD.Four
