import RP.SF167.Implication
namespace R67.Closure
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {a : X → X → Prop} {w : X → ℚ}
variable {s : State X} {u v x y : X} {t n : ℕ}


omit [Fintype X] [DecidableEq X] in
theorem tag_pos (p : Prop) {d : ℚ} (hd : 0 ≤ d) : 0 ≤ tag p d := by
  unfold tag;split <;> first | exact hd | exact le_rfl

omit [Fintype X] [DecidableEq X] in
theorem tag_le (p : Prop) {d : ℚ} (hd : 0 ≤ d) : tag p d ≤ d := by
  unfold tag;split <;> first | exact hd | exact le_rfl

omit [DecidableEq X] in
theorem pushed (h : Legal a w s) (hc : can s x) (hd : down a s x y) :
    Legal a w (send s x y (amount a s x y)) := by
  let d := amount a s x y
  obtain ⟨hp,hh,hb,_⟩ := range hc.1 hd
  have hl : s.1 y<s.1 x := hd.2
  refine ⟨?_,?_,?_,?_,?_,h.limit⟩
  · intro u v
    dsimp only [send]
    rw [h.skew u v,
      show tag ((u,v)=(x,y)) d=tag ((v,u)=(y,x)) d by simp [tag,and_comm],
      show tag ((u,v)=(y,x)) d=tag ((v,u)=(x,y)) d by simp [tag,and_comm]]
    ring
  · intro u v hn
    dsimp only [send]
    apply sub_nonpos.mpr
    apply le_trans _ (tag_pos _ hp.le)
    by_cases he : (u,v)=(x,y)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [tag,ite_eq_left rfl]
      linarith only [hb hn]
    rw [tag,ite_eq_right he,add_zero]
    exact h.cap u v hn
  · intro u
    dsimp only [send]
    rw [sum_sub_distrib,sum_add_distrib,circulated,circulated,h.excess u]
    ring
  · intro u v hv
    by_cases he : (u,v)=(y,x)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hl.le.trans (Nat.le_succ _)
    apply h.height u v
    rcases hv with ha|ha
    · exact Or.inl ha
    right
    dsimp only [send] at ha
    rw [show tag ((u,v)=(y,x)) d=0 from ite_eq_right he,sub_zero] at ha
    exact lt_of_le_of_lt (le_add_of_nonneg_right (tag_pos _ hp.le)) ha
  intro u hu
  dsimp only [send] at hu
  apply h.sink u
  have he : u≠x := by
    rintro rfl
    linarith only [hu,tag_le (u=u) hp.le,tag_pos (u=y) hp.le,hh]
  rw [tag,ite_eq_right he,sub_zero] at hu
  exact lt_of_le_of_lt (le_add_of_nonneg_right (tag_pos _ hp.le)) hu

omit [DecidableEq X] in
theorem falls (hd : down a s x y) (hu : down a (send s x y (amount a s x y)) u v)
    (hc : can s x) : down a s u v := by
  refine ⟨?_,hu.2⟩
  have hn : (u,v)≠(y,x) := by
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (hd.2.asymm hu.2)
  rcases hu.1 with hh|hh
  · exact Or.inl hh
  right
  dsimp only [send] at hh
  rw [show tag ((u,v)=(y,x)) (amount a s x y)=0 from ite_eq_right hn,sub_zero] at hh
  exact lt_of_le_of_lt (le_add_of_nonneg_right (tag_pos _ (range hc.1 hd).1.le)) hh

omit [DecidableEq X] in
theorem closed_edge (hd : down a s x y) (hc : can s x) (ht : amount a s x y<s.2.2 x) :
    ¬down a (send s x y (amount a s x y)) x y := by
  have hn : x≠y := fun h => hd.2.ne (congrArg s.1 h.symm)
  obtain ⟨ha,he⟩ := (range hc.1 hd).2.2.2 ht
  rintro ⟨h,_⟩
  have hh := h.resolve_left ha
  simp only [send,tag,he,Prod.mk.injEq,hn,false_and,ite_false,ite_true] at hh
  linarith only [hh]

end
end R67.Closure
