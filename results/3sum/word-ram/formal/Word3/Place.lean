import Word3.Arms
import Word3.GeomAtlas
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Face.Contact

/-! Simultaneous pricing in a single realization, for arbitrary fields.
No independent maxima of the six factors are taken. -/
noncomputable section
namespace Word3.Price
open OAI.LinearAlgebra.MatrixExponent Spectral
open scoped Classical NNReal

variable {F X : Type} [Field F] [MetricSpace X]

def Near (v : Fin 3 → X) (o : X) : Prop :=
  dist o (v 0) ≤ 1 ∧ dist o (v 1) ≤ 1 ∧ dist o (v 2) ≤ 1

theorem deliver [CompleteSpace X] (hp : Geom.AdmitsPrices F)
    (A : Prices.Atlas F X) (C : Routing.Comparison X)
    (v : Fin 3 → X) (hv : A.price v 2 ≤ 1) :
    Delivers (dist (v 1) (v 2)) (dist (v 2) (v 0)) (dist (v 0) (v 1))
      (fun o : {x // Near v x} => dist o.1 (v 0))
      (fun o => dist o.1 (v 1)) (fun o => dist o.1 (v 2)) := by
  intro a b c i j k μ ν ρ ha hb hc hi hj hk hμ hν hρ hsum
  obtain ⟨o,h₀,h₁,h₂,H⟩ := Geom.atlas_geometry hp A C v hv hμ hν hρ hsum
  obtain ⟨u,v',w,δ,ε,η,hu,hua,hv',hvb,hw,hwc,_,_,_,eq,c₂,c₀,c₁⟩ := H
  refine ⟨⟨o,h₀,h₁,h₂⟩, ⟨u,v',w,δ,ε,η,hu,hua.trans ha,hv',hvb.trans hb,
    hw,hwc.trans hc,?_,c₂ i j hi hj,c₀ j k hj hk,c₁ k i hk hi⟩⟩
  dsimp
  rw [eq]
  ring

def estimate (v : Fin 3 → X) (o : X) :=
  charge (dist (v 1) (v 2)) (dist (v 2) (v 0)) (dist (v 0) (v 1))
    (dist o (v 0)) (dist o (v 1)) (dist o (v 2))

theorem marked [CompleteSpace X] (hp : Geom.AdmitsPrices F)
    (A : Prices.Atlas F X) (C : Routing.Comparison X) (v : Fin 3 → X)
    (hv : A.price v 2 ≤ 1) {f : Rectangle.Point F} (hf : Monotone f)
    (hd : ∀ i j, dist (v i) (v j) = Rectangle.dist f i j) :
    ∃ o, Near v o ∧ estimate v o ≤ 12737/10000 := by
  let a := dist (v 1) (v 2)
  let b := dist (v 2) (v 0)
  let c := dist (v 0) (v 1)
  let q := (a+b+c)/2
  let x := q-a
  let y := q-b
  let z := q-c
  have ab : dist (v 0) (v 1) = x+y := by dsimp [x,y,q,c]; ring
  have ac : dist (v 0) (v 2) = x+z := by rw [dist_comm]; dsimp [x,z,q,b]; ring
  have bc : dist (v 1) (v 2) = y+z := by dsimp [y,z,q,a]; ring
  have P : Rectangle.Prices F x y z := ⟨f,hf,(hd 0 1).symm.trans ab,
    (hd 0 2).symm.trans ac,(hd 1 2).symm.trans bc⟩
  obtain ⟨hx,hy,hz⟩ := P.nonneg
  have bound : distortion x y z ≤ 1 := Rectangle.diagonal F x y z P
  have geo := deliver hp A C v hv
  have ca : dist (v 2) (v 0) = z+x := by rw [dist_comm,ac,add_comm]
  rw [ab,bc,ca] at geo
  have ok (i : Fin 3) : Near v (v i) := by
    unfold Near
    simp only [hd]
    exact ⟨(Rectangle.dist_bounds hf _ _).2,(Rectangle.dist_bounds hf _ _).2,
      (Rectangle.dist_bounds hf _ _).2⟩
  have p₀ : ∃ o : {u // Near v u}, dist o.1 (v 0) = 0 ∧
      dist o.1 (v 1) = x+y ∧ dist o.1 (v 2) = z+x :=
    ⟨⟨v 0,ok 0⟩,dist_self _,ab,(dist_comm _ _).trans ca⟩
  have p₁ : ∃ o : {u // Near v u}, dist o.1 (v 0) = x+y ∧
      dist o.1 (v 1) = 0 ∧ dist o.1 (v 2) = y+z :=
    ⟨⟨v 1,ok 1⟩,(dist_comm _ _).trans ab,dist_self _,bc⟩
  have p₂ : ∃ o : {u // Near v u}, dist o.1 (v 0) = z+x ∧
      dist o.1 (v 1) = y+z ∧ dist o.1 (v 2) = 0 :=
    ⟨⟨v 2,ok 2⟩,ca,(dist_comm _ _).trans bc,dist_self _⟩
  obtain ⟨o,h⟩ := arms hx hy hz bound geo p₀ p₁ p₂
  refine ⟨o,o.2,?_⟩
  unfold estimate
  rw [ab,bc,ca]
  exact h

end Word3.Price
