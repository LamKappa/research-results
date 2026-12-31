import BOne.BendCost

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Choose the tilt from the exact first derivative of the
perturbed cost. Its denominator is strictly positive in the limit. -/
variable {d p q k t T U a b x y ε : ℝ}

def normal (d p q T U ε : ℝ) :=
  p*weight d p q T U + π*ε*(grad d (p+q)+grad d (p-q))
def contrast (d p q T U ε : ℝ) :=
  q*sumSq d p q T U + π*ε*(grad d (p+q)-grad d (p-q))
def tiltAt (d p q T U ε : ℝ) := contrast d p q T U ε / normal d p q T U ε

theorem tiltAt_zero (d p q T U : ℝ) : tiltAt d p q T U 0 = q*mean d p q T U/p := by
  simp only [tiltAt,contrast,normal,mean,mul_zero,zero_mul,add_zero]
  ring

theorem normal_pos (w : Window p q T U) (d : ℝ) : 0 < normal d p q T U 0 := by
  simp only [normal,mul_zero,zero_mul,add_zero]
  exact mul_pos w.hp (w.weight d)

theorem perturbed (w : Window p q T U) (d ε : ℝ) (hn : 0 < normal d p q T U ε) :
    rate d p q (tiltAt d p q T U ε) T U ε = 0 := by
  have he : tiltAt d p q T U ε * normal d p q T U ε = contrast d p q T U ε :=
    div_mul_cancel₀ _ hn.ne'
  rw [rate,first_formula w.hp w.Tspan ⟨w.lo,w.hi⟩,feeD]
  unfold normal contrast at he
  linarith only [he]

theorem at_zero (w : Window p q T U) (d : ℝ) :
    0 < accel d p q (tiltAt d p q T U 0) T U 0 := by
  rw [accel,tiltAt_zero,mul_zero,zero_mul,add_zero]
  exact w.positive d

variable {I : Type*} {L : Filter I} {D P Q A B W V : I → ℝ}
theorem quad_lim (hd : Tendsto D L (𝓝 d)) (hp : Tendsto P L (𝓝 p))
    (hq : Tendsto Q L (𝓝 q)) (hk : Tendsto V L (𝓝 k)) :
    Tendsto (fun i => (D i,P i,Q i,V i)) L (𝓝 (d,p,q,k)) :=
  hd.prodMk_nhds (hp.prodMk_nhds (hq.prodMk_nhds hk))

structure Run (L : Filter I) (D P Q A B W : I → ℝ) (d p q T U : ℝ) : Prop where
  hd : Tendsto D L (𝓝 d)
  hp : Tendsto P L (𝓝 p)
  hq : Tendsto Q L (𝓝 q)
  ht : Tendsto A L (𝓝 T)
  hu : Tendsto B L (𝓝 U)
  he : Tendsto W L (𝓝 0)
  live : ∀ᶠ i in L, Window (P i) (Q i) (A i) (B i)
  stay : Window p q T U

variable (g : Run L D P Q A B W d p q T U)
include g

theorem Run.bounds : ∀ᶠ i in L, Span (A i) ∧ Span (B i) :=
  g.live.mono fun _ h => ⟨h.Tspan,h.Uspan⟩

theorem Run.moment_lim {F : Fn} (f : Regular F) (hk : Tendsto V L (𝓝 k)) :
    Tendsto (fun i => both F (D i,P i,Q i,V i) (A i) (B i)) L (𝓝 (both F (d,p,q,k) T U)) :=
  f.both_tend (v:=(d,p,q,k)) g.stay.hp (quad_lim g.hd g.hp g.hq hk) g.ht g.hu
    g.stay.Tspan g.stay.Uspan g.bounds

theorem Run.normal_lim :
    Tendsto (fun i => normal (D i) (P i) (Q i) (A i) (B i) (W i)) L (𝓝 (normal d p q T U 0)) :=
  (g.hp.mul (g.moment_lim good_mass (tendsto_const_nhds (x:=0)))).add
    ((g.he.const_mul π).mul ((grad_lim g.hd (g.hp.add g.hq)).add (grad_lim g.hd (g.hp.sub g.hq))))

theorem Run.contrast_lim :
    Tendsto (fun i => contrast (D i) (P i) (Q i) (A i) (B i) (W i)) L
      (𝓝 (contrast d p q T U 0)) :=
  (g.hq.mul (g.moment_lim good_moment (tendsto_const_nhds (x:=0)))).add
    ((g.he.const_mul π).mul ((grad_lim g.hd (g.hp.add g.hq)).sub (grad_lim g.hd (g.hp.sub g.hq))))

theorem Run.tilt_lim :
    Tendsto (fun i => tiltAt (D i) (P i) (Q i) (A i) (B i) (W i)) L
      (𝓝 (tiltAt d p q T U 0)) :=
  g.contrast_lim.div g.normal_lim (normal_pos g.stay d).ne'

end BOne.Bend
