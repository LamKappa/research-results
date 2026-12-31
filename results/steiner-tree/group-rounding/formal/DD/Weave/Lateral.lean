import DD.Weave.Partial
namespace DD.Weave
open Price KSum Early Tile Tile.Kind Twig Budget
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {a : Job} {b : Geo} {t y : BTree V} {w v d g : ℝ}

theorem side_payment (s : Setting A c a b) (q : Prong A c t w g)
    (ch : Late.cherry t) (y0 : ¬Late.cherry y)
    (lo : trigger t = trigger c.i ∨ trigger t = trigger c.j)
    (height : c.level4 = heightAfter y v)
    (sp : span c ≤ max 0 (c.left-w))
    (cost : rights y v d ≤ west c + east c)
    (price : a.special → slack y v/2 ≤ span c)
    (access : immediate y → ∀ {l}, 0 < l → l ≤ span c →
      0 < rateSide A c (trigger t) → e+rateSide A c (trigger t) ≤ Late.extra A c.tree 4 l) :
    ∃ extra, protectedValue A c t a g extra ∧
      asked a y v + D*Late.distance y ≤
        funds4 A c + (byside a).bill A y v d + extra := by
  have pay := cost.trans (full_earn s.twins.head)
  by_cases spc : a.special
  · have l := (s.config.permitted spc).2.1
    rw [byside,ite_eq_left spc,Order.bill,ite_eq_right y0,asked,ite_eq_left spc]
    have cc : Order.side.credit A y = D*Late.distance y := by
      simp [Order.credit,Order.interest,Order.portion]
    rw [cc,Order.restored,ite_eq_left (show (Order.side == Order.side) = true by rfl)]
    by_cases p : immediate y
    · have cap := price spc
      have o := cap.trans (show span c ≤ c.o from min_le_left ..)
      have small : room y v ≤ c.len4 := by
        rw [Site.len4,height,height_same,room];exact max_le_max le_rfl (sub_le_sub_right o _)
      have ok := buy_side s.twins.head lo (s.budget (Slot.lower l).1) p small cost
      refine ⟨spareSide A c (trigger t) y v,?_,?_⟩
      · rcases (show 0 ≤ rateSide A c (trigger t) from le_max_left ..).eq_or_lt with k|k
        · exact .inl (by rw [spareSide,←k,zero_mul])
        · have top := (room_le y v).trans cap
          exact .inr ⟨l,q.equals ch (by decide) (by decide) k.le
            (show 0 ≤ room y v from le_max_left ..) (top.trans sp)
              (fun x xn xu => access p xn (xu.trans top) k)⟩
      · have value : Order.side.scale y = 1/3 := by simp [Order.scale,p]
        rw [value];linarith only [ok]
    · have value : Order.side.scale y = 1 := by simp [Order.scale,p,Order.claim]
      exact ⟨0,.inl rfl,by rw [value,quarter,ite_eq_right p];linarith only [pay]⟩
  · refine ⟨0,.inl rfl,?_⟩
    rw [byside,ite_eq_right spc,Order.bill,ite_eq_right y0,asked,ite_eq_right spc]
    have h1 : Order.first.credit A y = D*Late.distance y := by simp [Order.credit,Order.interest,
      Order.portion]
    have h2 : Order.first.scale y = 1 := by simp [Order.scale,Order.claim]
    have h3 : Order.first.restored y v = 0 := rfl
    rw [h1,h2,h3]
    linarith only [pay]

namespace Setting
variable (s : Setting A c a b)
include s
theorem special_cap (y : a.special) : a.tgt b ≤ 2*span c := by
  obtain ⟨a1,l,k⟩ := s.config.permitted y
  have f : a.handler a.way := by simp [Role.handler,l,a1,k]
  have u := s.test.tag f
  rw [ite_eq_left y,s.clip] at u
  exact u

theorem lost_i (i : Late.cherry c.i) (j : ¬Late.cherry c.j) :
    ∃ extra, protectedValue A c c.i a 0 extra ∧
      sibling a b + D*Late.distance c.j ≤
        reserveSide A c + (byside a).bill A c.j c.b (c.d-c.u) + extra := by
  have eq : sibling a b = asked a c.j c.b := by
    rw [sibling,Job.tgt,ite_eq_left (s.c_i.trans i),s.v];rfl
  rw [eq]
  have h := s.twins.head
  apply side_payment s s.twins.l i j (.inl rfl) _
    (margin_reach h).2.1 (le_add_of_nonneg_left (show 0 ≤ west c from le_max_left ..))
  · intro sp
    have ok := s.special_cap sp
    rw [Job.tgt,ite_eq_left (s.c_i.trans i),s.v] at ok
    change c.v'/2 ≤ _;linarith only [ok]
  · exact fun r => fun x y => to_left s i r x y
  · rw [Site.level4,Late.cherry_height i h.part.left.legal h.part.legal.2.1,zero_add]

theorem lost_j (j : Late.cherry c.j) (i : ¬Late.cherry c.i) :
    ∃ extra, protectedValue A c c.j a c.g extra ∧
      sibling a b + D*Late.distance c.i ≤
        reserveSide A c + (byside a).bill A c.i c.a (c.d-c.v') + extra := by
  have eq : sibling a b = asked a c.i c.a := by
    rw [sibling,Job.tgt,s.c_i,ite_eq_right i,s.u];rfl
  rw [eq]
  have h := s.twins.head
  apply side_payment s s.twins.r j i (.inr rfl) _
    (margin_reach h).2.2 (le_add_of_nonneg_right (show 0 ≤ east c from le_max_left ..))
  · intro sp
    have ok := s.special_cap sp
    rw [Job.tgt,s.c_i,ite_eq_right i,s.u] at ok
    change c.u/2 ≤ _;linarith only [ok]
  · exact fun r => fun x y => to_right s j r x y
  · rw [Site.level4,Late.cherry_height j h.part.right.legal h.part.legal.2.2.2,add_zero]
end Setting
end
end DD.Weave
