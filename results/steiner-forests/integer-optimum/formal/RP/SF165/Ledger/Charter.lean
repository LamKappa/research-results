import RP.SF165.Rate.Graph.Ceiling
import RP.SF165.Core.Params

/-! Geometric promises of a single fixed pair of extensions and the
one-bit real-edge menu. Input words are full words, prices are indexed
by their projections. All amounts are fractions of the length of the
corresponding part of the plan. -/
namespace R65.Ledger
noncomputable section
open R67 R67.Guard Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [DecidableEq D] [Fintype D]

structure Card (D : Type) where
  inside : Mask D → Prop
  wall : Mask D → Prop
  light : Mask D → ℚ
  dark : Mask D → ℚ
  row : Mask D → ℚ

namespace Card
def exposed (F : Finset E) (s : E → Mask D) (R : Finset D) (x : Mask D) :=
  ∃ e ∈ F,clip R (s e)=x
def price (c : Card D) (x : Mask D) := if c.inside x then (1:ℚ) else c.row x
def limit (c : Card D) (x : Mask D) := c.wall x ∧ 1/2 ≤ c.dark x
def strong (c : Card D) (x : Mask D) :=
  2/3 ≤ c.light x ∧ 1/2-Cfg.portion/4 ≤ c.row x
def joint (c : Card D) (x : Mask D) := 2/3 ≤ c.light x ∧ 1/4 ≤ c.row x
def span (c : Card D) (x : Mask D) := 2/3 ≤ c.light x ∧ 1 ≤ c.dark x

def triple (c : Card D) (x y z : Mask D) :=
  (c.strong x ∧ c.strong y ∧ c.strong z) ∨
  (c.limit x ∧ c.joint y ∧ c.joint z) ∨
  (c.joint x ∧ c.limit y ∧ c.joint z) ∨
  (c.joint x ∧ c.joint y ∧ c.limit z) ∨
  (c.span x ∧ c.limit y ∧ c.limit z) ∨
  (c.limit x ∧ c.span y ∧ c.limit z) ∨
  (c.limit x ∧ c.limit y ∧ c.span z)
end Card

/-- H here is already projected, while I, sp, ask consist of full words.
The two inequalities and every local conclusion use the same Card. -/
structure Charter (F : Finset E) (s : E → Mask D) (R : Finset D) (H : Mask D)
    (sp ask : Finset (Mask D)) (c : Card D) : Prop where
  root : c.inside H
  origin : c.inside 0
  stable : ∀ x y,x+y=H → (c.inside x ↔ c.inside y)
  paid : ∀ i ∈ sp,c.wall (clip R i) → c.inside (clip R i)
  nonneg : ∀ x,0 ≤ c.light x ∧ 0 ≤ c.dark x ∧ 0 ≤ c.row x
  zero : c.light 0 = 1 ∧ c.dark 0 = 1
  visible : ∀ e ∈ F, let x := clip R (s e)
    x ≠ H → 1/2 ≤ c.light x
  single : ∀ e ∈ F, let x := clip R (s e)
    ¬c.inside x → (c.limit x ∨ 2/3 ≤ c.light x)
  anchored : ∀ e ∈ F,∀ f ∈ F,
    let x := clip R (s e)
    let y := clip R (s f)
    x+y=H → 1 ≤ c.light x+c.light y ∧
      (1 ≤ c.dark x+c.dark y ∨ ∃ i ∈ sp,x=clip R i ∨ y=clip R i)
  paired : ∀ x y,Card.exposed F s R x → Card.exposed F s R y →
    x+y=H → ¬c.inside x → c.limit x ∧ c.limit y
  proxy : ∀ e ∈ F,∀ f ∈ F,
    let x := clip R (s e)
    let y := clip R (s f)
    ¬c.inside (x+y) → x≠H → y≠H →
      1/2 ≤ c.dark x+c.dark y ∨ 4/3 ≤ c.light x+c.light y ∨
      (7/6 ≤ c.light x+c.light y ∧ Cfg.portion/4 ≤ c.row (x+y))
  double : ∀ i,Card.exposed F s R i → ¬c.inside i → ∀ e ∈ F,∀ f ∈ F,
    let x := clip R (s e)
    let y := clip R (s f)
    x+y+i=H → x≠H → y≠H →
      c.limit i ∨ c.joint i ∨ (2/3 ≤ c.light i ∧ 1/2 ≤ c.dark x+c.dark y)
  three : ∀ i ∈ ask,∀ j ∈ ask,∀ k ∈ ask,
    let x := clip R i
    let y := clip R j
    let z := clip R k
    Card.exposed F s R x → Card.exposed F s R y → Card.exposed F s R z →
    ¬c.inside x → ¬c.inside y → ¬c.inside z → x+y+z=H → c.triple x y z

def Trading (F : Finset E) (s : E → Mask D) (R : Finset D) (H : Mask D)
    (I : Finset (Mask D)) (fee : Mask D → ℚ) (w : E → ℚ) (L : ℚ) (c : Card D) :=
  fee H+(∑ e ∈ F,w e*c.light (clip R (s e))) ≤ L ∧
  (∑ i ∈ I,c.price (clip R i)*fee i)+(∑ e ∈ F,w e*c.dark (clip R (s e))) ≤ L

def Authorized : Prop :=
  ∀ {V E D : Type} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq E] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D} {R : Finset D} {H : Mask D}
    {I sp ask : Finset (Mask D)} {fee : Mask D → ℚ} {w : E → ℚ} {L : ℚ},
    g.Minimal P F → g.Routing P F s → H ∈ I → (∃ e ∈ F,s e=H) → clip R H≠0 →
    faithful (clip R) (rows id I) → sp ⊆ I → H ∉ sp → ask ⊆ I →
    (∀ i ∈ ask,∀ j ∈ ask,i+j ≠ H) →
    (∀ i ∈ I,0 ≤ fee i) → (∀ e ∈ F,0 ≤ w e) →
    Rate.Graph.Ceiling F s R I fee w L →
    ∃ c : Card D,Charter F s R (clip R H) sp ask c ∧ Trading F s R H I fee w L c

end
end R65.Ledger
