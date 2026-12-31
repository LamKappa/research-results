import DD.Weave.Lateral
namespace DD.Weave
open Price KSum Twig Early Tile Tile.Kind Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {a : Job} {b : Geo}
namespace Setting
variable (s : Setting A c a b)
include s

theorem near_left (i : Late.cherry c.i) (j : ¬Late.cherry c.j) : balance A a b c := by
  have f := s.chest_i i j
  rcases s.config.ordinary (s.nonsplit (.inl i)) with m|m
  · have nc : a.nearC a.way := by simp [Role.nearC,s.c_i,m,i]
    have u : Order.route a true = byside a :=
      Both.around true nc (fun e => j (s.j.mp e))
    obtain ⟨b0,b1,b2⟩ := s.lost_i i j
    have t := s.twins.l.pays_port s.config i b1
    rw [show Late.near c.i c.a = c.left from rfl,show slack c.i c.a = c.u from rfl] at t
    have e : tax a (face c.left c.u) 0 true = a.pathDebit b := by rw [s.debit_l m,i]
    rw [e,←s.due_l m] at t
    have v : costL A a c = carryFee A c.i := by rw [costL,Order.bill,ite_eq_left i]
    rw [balance,long_account,privateFee,ite_eq_left nc,newWidth,ite_eq_right (Both.uses_c nc).2.2,
      v,costR,u,leftExtra]
    linarith only [f,b2,t,s.step_l i j]
  · apply s.selected_j m j
    have k : west c + east c ≤ reserveSide A c := full_earn s.twins.head
    linarith only [f,k,mul_nonneg (bounds_cx a).1 (Late.across_nn c.i c.a c.j c.b)]

theorem near_right (j : Late.cherry c.j) (i : ¬Late.cherry c.i) : balance A a b c := by
  have f := s.chest_j j i
  rcases s.config.ordinary (s.nonsplit (.inr j)) with m|m
  · apply s.selected_i m i
    have k : west c + east c ≤ reserveSide A c := full_earn s.twins.head
    linarith only [f,k,mul_nonneg (bounds_cx a).1 (Late.across_nn c.j c.b c.i c.a)]
  · have nc : a.nearC a.way := by simp [Role.nearC,s.c_j,m,j]
    have u : Order.route a false = byside a :=
      Both.around false nc (fun e => i (s.i.mp e))
    obtain ⟨b0,b1,b2⟩ := s.lost_j j i
    have t := s.twins.r.pays_port s.config j b1
    rw [show Late.near c.j c.b = c.right from rfl,show slack c.j c.b = c.v' from rfl] at t
    have e : tax a (face c.right c.v') c.g true = a.pathDebit b := by rw [s.debit_r m,j]
    rw [e,←s.due_r m] at t
    have v : costR A a c = carryFee A c.j := by rw [costR,Order.bill,ite_eq_left j]
    rw [balance,long_account,privateFee,ite_eq_left nc,newWidth,ite_eq_right (Both.uses_c nc).2.2,
      v,costL,u,rightExtra]
    linarith only [f,b2,t,s.step_r j i]

end Setting
end
end DD.Weave
