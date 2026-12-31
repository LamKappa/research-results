import DD.Weave.Setting

namespace DD.Weave
open KSum Early Price Budget Twig Tile Tile.Kind
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι} {c : Site V}
  {a : Job} {b : Geo}

omit [DecidableEq V] in
theorem right0 (c : Site V) : 0 ≤ rightExtra c :=
  div_nonneg (excess0 ..) (by norm_num)
omit [DecidableEq V] in
theorem left0 (c : Site V) : 0 ≤ leftExtra c :=
  div_nonneg (excess0 ..) (by norm_num)

namespace Setting
variable (s : Setting A c a b)
include s

theorem neutral (i : ¬Late.cherry c.i) (j : ¬Late.cherry c.j) :
    chest A a c = plain A c ∧ a.chargeC b = 0 := by
  constructor
  · simp [chest,doubles,daylight,afterhours,uniform,i,j,Funds.add,plainMoney,plain]
  · simp [Job.chargeC,Signal.paired,s.c_i,s.c_j,i,j]

theorem selected_i (w : a.way = 0) (f : ¬Late.cherry c.i)
    (p : west c + east c + a.chargeC b ≤ chest A a c) : balance A a b c := by
  have l := s.twins.l.followed s.config f (c.d-c.v')
  have r := s.twins.r.not_followed (c.d-c.u)
  have u : ¬a.nearC a.way := by simp [Role.nearC,w,s.c_i,f]
  have v : ¬a.split := by simp [Job.split,w]
  have p1 : Order.route a false = chosen a.toRole := by
    rw [s.config.choose _ v u];simp [called,w]
  have p2 : Order.route a true = Order.idle := by
    rw [s.config.choose _ v u];simp [called,w,Job.split]
  rw [balance,s.config.empty u v,s.debit_l w,costL,costR,p1,p2]
  rw [show (Late.cherry c.i) = false by simpa using f]
  rw [show Late.near c.i c.a = c.left from rfl,show slack c.i c.a = c.u from rfl] at l
  unfold west east at p
  unfold rightExtra leftExtra
  linarith only [p,l,r,excess0 c.j.near c.b]

theorem selected_j (w : a.way = 1) (f : ¬Late.cherry c.j)
    (p : west c + east c + a.chargeC b ≤ chest A a c) : balance A a b c := by
  have l := s.twins.l.not_followed (c.d-c.v')
  have r := s.twins.r.followed s.config f (c.d-c.u)
  have u : ¬a.nearC a.way := by simp [Role.nearC,w,s.c_j,f]
  have v : ¬a.split := by simp [Job.split,w]
  have p1 : Order.route a false = Order.idle := by
    rw [s.config.choose _ v u];simp [called,w,Job.split]
  have p2 : Order.route a true = chosen a.toRole := by
    rw [s.config.choose _ v u];simp [called,w]
  rw [balance,s.config.empty u v,s.debit_r w,costL,costR,p1,p2,
    show (Late.cherry c.j) = false by simpa using f]
  rw [show Late.near c.j c.b = c.right from rfl,show slack c.j c.b = c.v' from rfl] at r
  unfold west east at p
  unfold rightExtra leftExtra
  linarith only [p,l,r,excess0 c.i.near c.a]

theorem simple (f : ¬Late.cherry c.i) (g : ¬Late.cherry c.j) (m : ¬a.split) :
    balance A a b c := by
  obtain ⟨l,r⟩ := s.neutral f g
  have p : west c + east c + a.chargeC b ≤ chest A a c := by
    rw [l,r,add_zero];exact rights_plain s.twins.head
  rcases s.config.ordinary m with w|w
  · exact s.selected_i w f p
  · exact s.selected_j w g p
end Setting
end
end DD.Weave
