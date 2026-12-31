import DD.Weave.Fresh
import DD.Weave.Fifty
import DD.Weave.Pledge
namespace DD.Weave
open KSum Price Early Twig Budget Tile Tile.Kind
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
   {t : BTree V} {c : Site V} {a : Job} {b : Geo} {g w r : ℝ}

def newArea (v g x : ℝ) (k : ℕ) :=
  if k < 2 then max 0 (v+g-Job.endAt k x) else 0

theorem fresh_slot (k : ℕ) (l : k < 2) : (Order.send k).limited := by
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> rfl

theorem newSide (s : Prong A c t w g) (q : Both a) (k : ℕ) (j : Bool)
    (l : a.lo) (m : a.split) (u : queueAt a j = k)
    (h : k = backlogOf t) (low : 6*g ≤ c.left) (far : c.left ≤ 2*t.near)
    (x : ∀ y, 0 < y → y ≤ r → wind A c ≤ Late.extra A c.tree 4 y) :
    limitedLine A t g a c j (wind A c*newArea r g t.near k) := by
  by_cases e : k < 2
  · have g0 := offset_at c.left g k s.root.head.x0 low far
    have v := delayed e h.symm s.child.legal
    have h1 : doorstep t ≤ Job.endAt k t.near - g + g := by simpa using v
    have amt := s.refill h1 g0 x
    rw [limitedLine,split_receiver m q s.root,ite_eq_left l,split_wing q m,
        ite_eq_left l,u,Order.stack,ite_eq_left (fresh_slot k e),newArea,ite_eq_left e,
        show r+g-Job.endAt k t.near = r-(Job.endAt k t.near-g) by ring]
    exact amt
  · rw [newArea,ite_eq_right e,mul_zero]
    exact one_wing s j m q

namespace Setting
variable (s : Setting A c a b)
include s

theorem space_end (o : 0 < c.o) :
    b.w = c.a ∧ b.W = c.b ∧ b.G = c.i.near ∧ b.H = c.j.near ∧
    c.left ≤ 2*c.i.near ∧ c.left ≤ 2*c.j.near := by
  have q := s.twins.head.overlap_range
  have i := exact_length (t:=c.i) (w:=c.a) (o.trans_le q.2.1)
  have j := exact_length (t:=c.j) (w:=c.b) (o.trans_le q.2.2.1)
  have l := remainL c
  have r := remainR c
  rw [i,add_zero] at l
  rw [j,add_zero] at r
  have left := (arm_eq c.i c.a).2
  have right := (arm_eq c.j c.b).2
  rw [i,sub_zero] at left
  rw [j,sub_zero] at right
  have g : b.G = c.i.near := s.G.trans left.symm
  have h : b.H = c.j.near := s.H.trans right.symm
  have z := s.test.toMeasured.toLegal
  have left' : c.left ≤ 2*b.G := by
    rw [←s.x,Geo.G,Geo.w]
    linarith only [z.u0]
  have right' : c.left ≤ 2*b.H := by
    rw [←s.x,Geo.H,Geo.W]
    linarith only [z.v0,z.xy]
  exact ⟨s.w.trans l,s.W.trans r,g,h,by rw [←g];exact left',by rw [←h];exact right'⟩

theorem early_contacts (m : a.newTurn) (o : 0 < c.o) :
    ∀ l, 0 < l → l ≤ a.available b → wind A c ≤ Late.extra A c.tree 4 l := by
  obtain ⟨u,_,l0,r0⟩ := renew m
  obtain ⟨v,w,l,r,_⟩ := s.space_end o
  obtain ⟨g,h⟩ := s.waits u
  have z : a.available b ≤ c.left-Job.pushed a.left c.a c.i.near := by
    rw [Job.available,s.x,v,l]
    exact sub_le_sub_left (le_max_left ..) _
  have y : a.available b ≤ c.left-Job.pushed a.right c.b c.j.near := by
    rw [Job.available,s.x,w,r]
    exact sub_le_sub_left (le_max_right ..) _
  intro t _ p
  exact extra_wind s.twins.head (backup s.twins.l _ l0 g.symm z _ p)
    (backup s.twins.r _ r0 h.symm y _ p)

theorem second_turn (m : a.split) (v : a.newTurn) (o : 0 < c.o)
    (early : 2/5*(west c + east c) + sigmaCharge A c ≤ plain A c) :
    balance A a b c := by
  obtain ⟨u,h,l0,r0⟩ := renew v
  obtain ⟨_,_,l,r,x,y⟩ := s.space_end o
  obtain ⟨w1,w2⟩ := s.waits u
  have f := s.config.split m
  have d : a.dual := by simp [Role.dual,f.1,f.2.1,f.2.2.1,f.2.2.2]
  have g1 : 6*(0:ℝ) ≤ c.left := by simpa using s.twins.head.x0
  have g2 : 6*c.g ≤ c.left := by rw [←s.g,←s.x];exact (s.test.close d m).2.2
  have p := s.early_contacts v o
  have nl := newSide s.twins.l s.config a.left false h m rfl w1 g1 x p
  have nr := newSide s.twins.r s.config a.right true h m rfl w2 g2 y p
  apply s.split_sum m nl nr
  have pos : 0 ≤ a.area b := by
    rw [Job.area];apply add_nonneg <;> split <;> first | exact le_max_left .. | exact le_rfl
  have ratio := price_new s.twins.head pos
  have a0 : a.area b = newArea (a.available b) 0 c.i.near a.left +
      newArea (a.available b) c.g c.j.near a.right := by
    rw [Job.area,l,r,s.g];simp [newArea]
  have e : (Order.route a false).scale c.i = 2/5 := by
    rw [split_wing s.config m,ite_eq_left h];exact spread_claim _ l0 _
  have t : (Order.route a true).scale c.j = 2/5 := by
    rw [split_wing s.config m,ite_eq_left h];exact spread_claim _ r0 _
  rw [e,t,newWidth,ite_eq_left v,s.o]
  rw [a0] at ratio
  rw [a0]
  linarith only [early,ratio]

end Setting
end
end DD.Weave
