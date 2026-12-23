import Candidate.ProjectedPair
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}


def firstHas (w : Route.Series V) (x : V) := (true,x) ∈ Route.placements w

def outward (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V) (p : List (V × Rat)) :=
  areaX d se t (moves o (roadList o p))

def younger (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V) (p : List (V × Rat))
    (time : Rat) :=
  areaI d se t (lateEdges o p time)

def original (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V) (p : List (V × Rat)) :=
  areaI d se t (moves o (roadList o p))

structure Shadow (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (X : List V) (r : V → Rat) (time C : Rat) (p : List (V × Rat))
    (j : V) (w : Route.Series V) : Prop where
  point : j ∈ X
  route : Route.Routing X (mustStay pool (project d se t o) r time) o j w
  head : ∀ z ∈ o::(prefixAt p time).map Prod.fst, project d se t o z ∈ X →
    firstHas w (project d se t o z)
  joint : Route.work d w ≤ outward d se t o p + 6*tau*C
  tail : sumOn (labelList se t) (younger d se t o p time) + Route.toll d false w ≤
    C-time+6*tau*C

theorem outside_increases {g l : Graph V} (d : Space V) (se : List (Ball V)) (t : Stage V)
    (sub : g.Sublist l) : areaX d se t g ≤ areaX d se t l := by
  apply sub_cost _ _ sub
  intro a;rw [outsideBill];split
  · exact Rat.le_refl
  · exact d.pos ..

theorem Geometry.shadow (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (unseen : ∃ v ∈ pool, time < r v)
    (sub : X ⊆ backbone d pool se t o) (home : o ∈ X) :
    ∃ j w, Shadow d pool se t o X r time C p j w := by
  have depot : project d se t o o ∈ X := by rw [atRoot];exact home
  obtain ⟨x,L,R,cut⟩ := junction (project d se t o) depot p time
  obtain ⟨u,v,g,f,hu,hv⟩ := h.segments all clock pos sub home cut
  obtain ⟨_,back,price⟩ := Route.joined_prices d o (project d se t o x) u v
  refine ⟨_,_,cut.visit,g,fun z m n => (Route.joined_head ..).mpr (f z m n),?_,?_⟩
  · rw [price,outward,cut.arcs]
    have lim := limit_out h clock (List.Sublist.refl _)
    rw [cut.arcs,external_join] at lim;grind
  · rw [back,younger]
    have q : (lateEdges o p time).Sublist (moves o (roadList o p)) := by
      rw [edge_cut];exact List.sublist_append_right ..
    have u := limit_out h clock (cut.after.trans q)
    have w := outside_increases d se t cut.after
    have k := inside_sum h.assembly.coarse h.assembly.data (lateEdges o p time)
    have total := clock.available pos unseen
    have nn : 0 ≤ linkSum d pool se s t o := nn_sum (fun _ _ => link_positive ..)
    grind

variable {j : V} {w : Route.Series V}
theorem Shadow.enough (e : Shadow d pool se t o X r time C p j w)
    (clock : Dated d r pool o C p) : Route.work d w ≤ 2*C := by
  have b : outward d se t o p ≤ C :=
    Rat.le_trans (sum_outside d se t _).2 clock.length
  have f := Rat.mul_le_mul_of_nonneg_right (show 6*tau ≤ 1 by decide +kernel) clock.nonneg
  have := e.joint
  grind

end OnlineRTSP.Geo
