import RP.SF165.Rate.Graph.Proxy

/-! The tariffs in this file are in units of physical waiting time
(down) or public row fee (ordinaryExtra, jointExtra), respectively. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E M : Type} [AddCommGroup M] [Module Bit M]
  [DecidableEq X] [DecidableEq E] [Fintype E] {G : Ends X E} {v : E → M}
  {h i j : E} {W : Submodule Bit M} {x : M} {p : Selection G h}

def FreeBridgeAt (v : E → M) (h : E) (W : Submodule Bit M) (x : M) :=
  ∃ i,v i=x ∧ FreeBridge v h W i

def down (v : E → M) (h : E) (W : Submodule Bit M) (x : M) : ℚ :=
  if x=0 ∨ FreeBridgeAt v h W x then 1 else if FreeAt v h W x then 1/2 else 0

def StrongAt (G : Ends X E) (v : E → M) (h : E) (x : M) :=
  ∃ i,v i=x ∧ Strong G h i

def JointAt (G : Ends X E) (v : E → M) (h : E) (W : Submodule Bit M)
    (p : Selection G h) (x : M) :=
  ∃ i,v i=x ∧ Joint G v h W p i

def ordinaryUnits (v : E → M) (h : E) (W : Submodule Bit M) (x : M) : ℕ :=
  if Proxy v h W x then 1 else 0

def jointUnits (G : Ends X E) (v : E → M) (h : E) (W : Submodule Bit M)
    (p : Selection G h) (x : M) : ℕ :=
  if StrongAt G v h x then 2 else if JointAt G v h W p x then 1 else 0

def ordinaryExtra (v : E → M) (h : E) (W : Submodule Bit M) (x : M) : ℚ :=
  (ordinaryUnits v h W x : ℚ)/4

def jointExtra (G : Ends X E) (v : E → M) (h : E) (W : Submodule Bit M)
    (p : Selection G h) (x : M) : ℚ :=
  (jointUnits G v h W p x : ℚ)/4

theorem down_zero (v : E → M) (h : E) (W : Submodule Bit M) :
    down v h W 0=1 := by simp [down]

theorem FreeBridge.down_eq (hi : FreeBridge v h W i) : down v h W (v i)=1 :=
  ite_eq_left (Or.inr (show FreeBridgeAt v h W (v i) from ⟨i,rfl,hi⟩))

theorem FreeAt.down_le (hi : FreeAt v h W x) : 1/2 ≤ down v h W x := by
  rw [down,ite_eq_left hi]
  split <;> norm_num

theorem Free.down_eq (hi : Free v h W i) (c : Code G v) : down v h W (v i)=1/2 := by
  have hn : ¬FreeBridgeAt v h W (v i) := by
    rintro ⟨j,he,hj⟩
    have eq := c.unique he
    subst j
    exact (mem_filter.mp hj.1).2.1 (mem_rim.mpr (.inr hi.1))
  have hf : FreeAt v h W (v i) := ⟨i,rfl,hi⟩
  simp [down,c.nonzero i,hn,hf]

theorem down_range (v : E → M) (h : E) (W : Submodule Bit M) (x : M) :
    0 ≤ down v h W x ∧ down v h W x ≤ 1 := by
  unfold down
  split_ifs <;> norm_num

theorem Proxy.extra (hp : Proxy v h W x) : ordinaryExtra v h W x=1/4 := by
  simp [ordinaryExtra,ordinaryUnits,hp]

theorem outside_extra (hi : v i ∉ whole v h) (W : Submodule Bit M) :
    ordinaryExtra v h W (v i) = 1/4 :=
  Proxy.extra ⟨i,hi,rfl⟩

theorem Strong.extra (hi : Strong G h i) (v : E → M)
    (W : Submodule Bit M) (p : Selection G h) :
    jointExtra G v h W p (v i)=1/2 := by
  have hx : StrongAt G v h (v i) := ⟨i,rfl,hi⟩
  norm_num [jointExtra,jointUnits,hx]

theorem Joint.extra (hi : Joint G v h W p i) : 1/4 ≤ jointExtra G v h W p (v i) := by
  have hx : JointAt G v h W p (v i) := ⟨i,rfl,hi⟩
  rw [jointExtra,jointUnits,ite_eq_left hx]
  split <;> norm_num

theorem ordinary_range (v : E → M) (h : E) (W : Submodule Bit M) (x : M) :
    0 ≤ ordinaryExtra v h W x ∧ ordinaryExtra v h W x ≤ 1/4 := by
  unfold ordinaryExtra ordinaryUnits
  split_ifs <;> norm_num

theorem joint_range (G : Ends X E) (v : E → M) (h : E) (W : Submodule Bit M)
    (p : Selection G h) (x : M) :
    0 ≤ jointExtra G v h W p x ∧ jointExtra G v h W p x ≤ 1/2 := by
  unfold jointExtra jointUnits
  split_ifs <;> norm_num

theorem ordinary_pos (hp : 0 < ordinaryUnits v h W x) :
    ∃ e,v e ∉ whole v h ∧ W.mkQ x=W.mkQ (v e) ∧ ordinaryUnits v h W x ≤ 1 := by
  by_cases hh : Proxy v h W x
  · obtain ⟨e,hi,he⟩ := show Proxy v h W x from hh
    exact ⟨e,hi,he,by simp [ordinaryUnits,hh]⟩
  simp [ordinaryUnits,hh] at hp

theorem Code.joint_pos (c : Code G v) (hp : 0 < jointUnits G v h W p x) :
    ∃ e,(v e ∉ whole v h ∧ Admissible G h v W p e) ∧ W.mkQ x=W.mkQ (v e) ∧
      jointUnits G v h W p x ≤ shares G h e := by
  by_cases hs : StrongAt G v h x
  · obtain ⟨e,he,hi⟩ := show StrongAt G v h x from hs
    exact ⟨e,hi.joint c,congrArg W.mkQ he.symm,by rw [jointUnits,ite_eq_left hs,hi.share]⟩
  by_cases ha : JointAt G v h W p x
  · obtain ⟨e,he,hi⟩ := show JointAt G v h W p x from ha
    exact ⟨e,hi,congrArg W.mkQ he.symm,by
      rw [jointUnits,ite_eq_right hs,ite_eq_left ha]
      exact share_min G h e⟩
  simp [jointUnits,hs,ha] at hp

end
end R65.Rate.Graph
