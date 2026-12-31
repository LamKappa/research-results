import DD.Weave.Subsidy
import DD.Weave.Neighbor
import DD.Weave.Report
namespace DD.Weave
open Price KSum Twig Early Tile Tile.Kind Budget Finset
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {a : Job} {b : Geo} {c : Site V} {t y : BTree V} {w g h v d : ℝ} {z : V}

def room (t : BTree V) (w : ℝ) := max 0 (slack t w/2-freeFall t w)
def rateSide (A : World V ι) (c : Site V) (z : V) := max 0 (e₃-sideRisk A c z)
def spareSide (A : World V ι) (c : Site V) (z : V) (y : BTree V) (v : ℝ) :=
  rateSide A c z * room y v

def asked (a : Job) (y : BTree V) (v : ℝ) := if a.special then 23/4000*slack y v else 0
def byside (a : Job) := if a.special then Order.side else Order.first

omit [DecidableEq V] in
theorem room_le (y : BTree V) (v : ℝ) : room y v ≤ slack y v/2 :=
  max_le (div_nonneg (le_max_left ..) (by norm_num)) (sub_le_self _ (floor0 ..))

omit [DecidableEq V] in
theorem small_restore (t : BTree V) (w : ℝ) (b : immediate t) :
    23/4000*slack t w = quarter t w + 23/2000*room t w := by
  rw [quarter,ite_eq_left b,room]
  rcases le_total (slack t w/2) (freeFall t w) with z|z
  · rw [min_eq_left z,max_eq_left (sub_nonpos.mpr z)];ring
  · rw [min_eq_right z,max_eq_right (sub_nonneg.mpr z)];ring

theorem buy_side (m : c.OK A) (r : z = trigger c.i ∨ z = trigger c.j)
    (k : A.extra c.tree = 0) (i : immediate y) (x : room y v ≤ c.len4)
    (p : rights y v d ≤ west c + east c) :
    1/3*rights y v d + 23/4000*slack y v ≤
      funds4 A c + quarter y v + spareSide A c z y v := by
  have h := partial_earn m r k (show 0 ≤ room y v from le_max_left ..) x
  have cm : 23/2000 ≤ rateSide A c z + sideRisk A c z := by
    have l := Price.extra_lower.2.2.2.1
    linarith only [l,(show e₃-sideRisk A c z ≤ rateSide A c z from le_max_right ..)]
  have z0 := mul_le_mul_of_nonneg_right cm (show 0 ≤ room y v from le_max_left ..)
  rw [small_restore y v i,spareSide]
  linarith only [p,h,z0]

theorem to_left (s : Setting A c a b) (li : Late.cherry c.i)
    (near : immediate c.j) {l : ℝ} (l0 : 0 < l) (lc : l ≤ span c)
    (pos : 0 < rateSide A c (trigger c.i)) :
    e+rateSide A c (trigger c.i) ≤ Late.extra A c.tree 4 l := by
  have u := margin_reach s.twins.head
  obtain ⟨r,h⟩ := s.twins.l.cherry_letters li l0 (lc.trans u.2.1)
  have p := s.twins.r.report near ((le_max_iff.mp (lc.trans u.2.2)).resolve_left l0.not_ge)
  have g : ({c.first,c.second,trigger c.i}:Finset V) ⊆ Late.sites c.tree l := by
    simp only [insert_subset_iff,singleton_subset_iff];exact ⟨r,p,h⟩
  have t := Late.three_pay s.twins.head.part.left.rep s.twins.head.part.right.rep
    (s.twins.head.part.left.sub (hits c.i)) g
  rw [rateSide,max_eq_right ((lt_max_iff.mp pos).resolve_left (lt_irrefl _)).le,←add_sub_assoc]
  exact t

theorem to_right (s : Setting A c a b) (li : Late.cherry c.j)
    (near : immediate c.i) {l : ℝ} (l0 : 0 < l) (lc : l ≤ span c)
    (pos : 0 < rateSide A c (trigger c.j)) :
    e+rateSide A c (trigger c.j) ≤ Late.extra A c.tree 4 l := by
  have u := margin_reach s.twins.head
  obtain ⟨r,h⟩ := s.twins.r.cherry_letters li l0 (lc.trans u.2.2)
  have p := s.twins.l.report near ((le_max_iff.mp (lc.trans u.2.1)).resolve_left l0.not_ge)
  have g : ({c.first,c.second,trigger c.j}:Finset V) ⊆ Late.sites c.tree l := by
    simp only [insert_subset_iff,singleton_subset_iff];exact ⟨p,r,h⟩
  have t := Late.three_pay s.twins.head.part.left.rep s.twins.head.part.right.rep
    (s.twins.head.part.right.sub (hits c.j)) g
  rw [rateSide,max_eq_right ((lt_max_iff.mp pos).resolve_left (lt_irrefl _)).le,←add_sub_assoc]
  exact t

end
end DD.Weave
