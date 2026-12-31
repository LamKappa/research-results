import DD.Weave.BasicSide
namespace DD.Weave
open Price KSum Twig Early Tile Tile.Kind Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {a : Job} {b : Geo}

def evening (A : World V ι) (a : Job) (c : Site V) :=
  if a.lo then extraLate A c * span c else 0

theorem cover_extra (h : c.OK A) (i : Late.cherry c.i) (j : Late.cherry c.j)
    {t : BTree V} {w g : ℝ} (q : Prong A c t w g) (k : Late.cherry t)
    (v : span c ≤ max 0 (c.left-w)) (a : Job) :
    protectedValue A c t a g (evening A a c) := by
  by_cases m : a.lo
  · rw [evening,ite_eq_left m]
    rcases (show 0 ≤ extraLate A c from le_max_left ..).eq_or_lt with e|e
    · exact .inl (by rw [←e,zero_mul])
    · exact .inr ⟨m,q.equals k (by decide) (by decide) e.le (margin_reach h).1 v
        (fun l p z => duo_bonus h i j l p z e)⟩
  · exact .inl (ite_eq_right m)

namespace Setting
variable (s : Setting A c a b)
include s

theorem duo_chest (i : Late.cherry c.i) (j : Late.cherry c.j) :
    a.chargeC b ≤ chest A a c + evening A a c := by
  have ic := s.i.mpr i
  have jc := s.j.mpr j
  have rp : Signal.paired a := by simp [Signal.paired,ic,jc]
  have s1 : a.singleExtra b = c.lenL+c.lenR := by
    rw [Job.singleExtra,ite_eq_left rp,s.u,s.z,s.v,cherry_both s.twins.head i j]
  have s2 : min b.o (b.u+b.v-b.k) = c.overlapPay := by rw [s.o,s.u,s.v,s.k];rfl
  have z := (margin_reach s.twins.head).1
  have nr : 0 ≤ rider A c := le_max_left ..
  have m : 19/1000 - extraLate A c ≤ rider A c := le_max_right ..
  rw [Job.chargeC,s1,s2,s.o,s.clip,s.mult]
  simp only [rp,ic,jc,BEq.rfl,Bool.true_or,Bool.and_true,Bool.true_and,ite_true,
    chest,doubles,daylight,afterhours,i,j,Funds.add,twinMoney,evening]
  rcases s.config.legal.parent with k|k
  · have f : ¬a.lo := by simp [Role.lo,k]
    simp [k,f];ring_nf;exact le_refl _
  · by_cases v : a.lo
    · simp [k,v];linarith only [mul_le_mul_of_nonneg_right m z]
    · simp [k,v];linarith only [mul_nonneg nr z]

theorem duo_across (i : Late.cherry c.i) (j : Late.cherry c.j) :
    a.across b = oncherry a b := by
  have ic := s.i.mpr i
  have jc := s.j.mpr j
  have d : ¬a.split := fun g => by have y := (s.config.split g).2.2.1;rw [ic] at y;cases y
  have u : a.nearC a.way := by
    rcases s.config.ordinary d with x|x <;> simp [Role.nearC,x,ic,jc]
  have y : ¬a.adjacent := by simp [Role.adjacent,ic,jc]
  have v : ¬a.special := fun x => y (s.config.permitted x).1
  rw [long_account]
  simp [privateFee,u,onOther,y,sibling,v,newWidth,(Both.uses_c u).2.2]

theorem duo (i : Late.cherry c.i) (j : Late.cherry c.j) : balance A a b c := by
  have m := s.twins
  have z := margin_reach m.head
  have u := s.duo_chest i j
  rw [balance,s.duo_across i j,costL,costR,Order.bill,ite_eq_left i,Order.bill,ite_eq_left j]
  have d : ¬a.split := fun g => by
    have f := (s.config.split g).2.2.1;rw [s.i.mpr i] at f;cases f
  rcases s.config.ordinary d with l|r
  · have t := m.l.pays_port s.config i (cover_extra m.head i j m.l i z.2.1 a)
    rw [s.debit_l l,s.due_l l,i]
    rw [show Late.near c.i c.a = c.left from rfl,show slack c.i c.a = c.u from rfl] at t
    unfold leftExtra
    linarith only [u,t,carry_ok m.head.part.right j,right0 c]
  · have t := m.r.pays_port s.config j (cover_extra m.head i j m.r j z.2.2 a)
    rw [s.debit_r r,s.due_r r,j]
    rw [show Late.near c.j c.b = c.right from rfl,show slack c.j c.b = c.v' from rfl] at t
    unfold rightExtra
    linarith only [u,t,carry_ok m.head.part.left i,left0 c]

end Setting
end
end DD.Weave
