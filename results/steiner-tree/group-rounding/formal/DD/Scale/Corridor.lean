import DD.Scale.Pool
import DD.Scale.Track
/-! A shortest link crossing a prescribed coarsening of the old
classes uses an old edge only in the first or last half of the old
threshold. The labels need not be the labels of the comparison forest. -/
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]

structure Band (G : Network V E) (c : E → ℝ) (H : Finset E) (T : Finset V)
    (f g : V → V) (a b : ℝ) : Prop where
  nn : ∀ e, 0 ≤ c e
  low : 0 ≤ a
  order : a < b
  small : Level G c T H a f
  big : Level G c T H b g

variable {G : Network V E} {c : E → ℝ} {H F P : Finset E} {T B : Finset V}
    {f g j : V → V} {a b d : ℝ} {x y v u r z : V}

namespace Band
variable (s : Band G c H T f g a b)
include s

omit [DecidableEq V] in
theorem b0 : 0 < b := s.low.trans_lt s.order

omit [DecidableEq V] in
theorem stabilize (v : V) : g (f v) = g v := s.small.desc s.big (Subset.refl _) s.order.le _

theorem representative (t : v ∈ bucket T g r) : f v ∈ bucket T g r :=
  s.small.earlier s.big (Subset.refl _) s.order.le t

omit s in
theorem near_medial (e : x ∈ bucket T g r) (m : y ∈ bucket T g r)
    (le : d ≤ b) (u : Splits G c F x y v d) :
    covered G c F b (bucket T g r) v := by
  rcases half u le with q|q
  · exact ⟨_,e,q⟩
  · exact ⟨_,m,q⟩

theorem old_name (k : F ⊆ H) (top : covered G c F b (bucket T g r) v)
    (e : u ∈ T) (h : Close G c F u v (a/2)) : u ∈ bucket T g r := by
  obtain ⟨w,p,q⟩ := top
  have m := inside.mp p
  have m1 := s.big.short _ e _ m.1 (((h.join q.flip s.nn).within k).relax
    (by linarith [s.order]))
  exact inside.mpr ⟨e,m1.trans m.2⟩
end Band

structure Cheapest (G : Network V E) (c : E → ℝ) (F : Finset E) (B : Finset V)
    (j : V → V) (x y : V) (d : ℝ) : Prop where
  left : x ∈ B
  right : y ∈ B
  separate : j x ≠ j y
  least : ∀ x ∈ B, ∀ y ∈ B, j x ≠ j y → ∀ t, Close G c F x y t → d ≤ t

def respects (B : Finset V) (f j : V → V) :=
  ∀ x ∈ B, ∀ y ∈ B, f x = f y → j x = j y

theorem old_edge (s : Band G c H T f g a b) (k : F ⊆ H)
    (same : respects (bucket T g r) f j)
    (best : Cheapest G c F (bucket T g r) j x y d) (dt : d ≤ b)
    {p q : ℝ} {i : E} (l : Close G c F x u p)
    (m : i ∈ F) (step : G.ends i = (u,v) ∨ G.ends i = (v,u))
    (h : Close G c F v y q) (eq : p+c i+q = d) :
    i ∈ slice G c F b (bucket T g r) ∧
      (i ∈ pool G c F a T f → p+c i ≤ a/2 ∨ c i+q ≤ a/2) := by
  have walk := Close.one m step c
  have lv : Splits G c F x y u d := ⟨p,c i+q,l.nn s.nn,add_nonneg (s.nn _) (h.nn s.nn),
    by linarith only [eq],l,walk.join h s.nn⟩
  have rv : Splits G c F x y v d := ⟨p+c i,q,add_nonneg (l.nn s.nn) (s.nn _),h.nn s.nn,
    eq,l.join walk s.nn,h⟩
  have lc := Band.near_medial best.left best.right dt lv
  have rc := Band.near_medial best.left best.right dt rv
  refine ⟨(tagged step).mpr ⟨m,lc,rc⟩,?_⟩
  intro old
  obtain ⟨_,_,sv⟩ := mem_biUnion.mp old
  obtain ⟨_,⟨w,lt,lp⟩,⟨z,rt,rp⟩⟩ := (tagged step).mp sv
  have l1 := inside.mp lt
  have r1 := inside.mp rt
  have l2 := s.old_name k lc l1.1 lp
  have r2 := s.old_name k rc r1.1 rp
  have cur := same _ l2 _ r2 (l1.2.trans r1.2.symm)
  by_cases nw : j x = j w
  · have ne : j z ≠ j y := by rw [←cur,←nw];exact best.separate
    have pr := best.least _ r2 _ best.right ne _ (rp.join h s.nn)
    left;linarith only [eq,pr]
  · have pr := best.least _ best.left _ l2 nw _ (l.join lp.flip s.nn)
    right;linarith only [eq,pr]
end
end DD.Scale
