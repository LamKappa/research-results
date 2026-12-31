import DD.Settlement
/-!
A deterministic local elimination of reservation coins. A descent of
gross saving r is taken in excess of the two turn caps it could suppress.
Paying this fixed threshold is dual to keeping at most a specified mass.
No decisions here are made by the graph algorithm.
-/
namespace DD.Late
open Port
noncomputable section

def Plan (a : Port) (wet : Prop) (x toward limit cost : ℝ) : Prop :=
  ∃ z ≤ limit, Bound a wet x toward z cost

variable {a b : Port} {M N : Prop} {x y z w H L P Q A B T r d : ℝ}

theorem Bound.up (h : Bound a M x y z P) (le : P ≤ Q) :
    Bound a M x y z Q := by
  exact ⟨h.nonneg,h.normal.trans le,fun m => (h.closed m).trans (by linarith),
    fun m => (h.served m).trans (by linarith),fun t => (h.turn t).trans le⟩

theorem Plan.nonneg (h : Plan a M x y A P) : 0 ≤ A := by
  obtain ⟨_,u,g⟩ := h;exact g.nonneg.trans u

theorem Plan.normal (h : Plan a M x y A P) : a.o ≤ P := by
  obtain ⟨_,_,g⟩ := h;exact g.normal

theorem Plan.close (h : Plan a M x y A P) : Bound a M x y 0 (P+A) := by
  obtain ⟨z,hz,g⟩ := h
  refine ⟨le_rfl,by linarith [g.normal,g.nonneg],fun m => ?_,fun m => ?_,?_⟩
  · linarith [g.closed m]
  · linarith [g.served m,g.nonneg]
  · intro c;exact (lt_irrefl _ c).elim

theorem Plan.quiet (hl : a.lawful) (z : 0 ≤ A)
    (normal : ¬M → a.o ≤ P) (closed : M → a.c ≤ P) (served : M → a.wait ≤ x) :
    Plan a M x y A P := ⟨0,z,Bound.quiet a M x y P hl closed normal served⟩

theorem Plan.up (h : Plan a M x y A P) (le : P ≤ Q) : Plan a M x y A Q := by
  obtain ⟨d,e,c⟩ := h;exact ⟨_,e,c.up le⟩

theorem Plan.exit [Decidable M] (h : Plan a M x y A P) :
    (if M then min a.c (a.o+y) else a.o+y) ≤ P+(if M then 0 else y) := by
  obtain ⟨_,_,g⟩ := h;exact Late.exit g

theorem fork_wet (u : Plan a M x y A P) (v : Plan b N y x B Q)
    (m : M) (n : N) (e : (a.join b).lawful) (hw : 0 ≤ w)
    (land : (a.join b).wait ≤ H) (z : 0 ≤ T)
    (reward : r ≤ max 0 (max (a.premium-b.wait) (b.premium-a.wait))) :
    Plan ((a.join b).edge w) (M ∨ N) (w+H) L T (P+Q-max 0 (r-(A+B))) := by
  apply Plan.quiet (e.edge hw) z (fun h => (h (.inl m)).elim) _ (fun _ => ?_)
  · intro _
    have joint := joint_wet u.close v.close m n reward
    obtain ⟨_,_,a'⟩ := u
    obtain ⟨_,_,b'⟩ := v
    change (a.join b).c ≤ _
    have basic := both_wet a' b' m n
    rcases max_choice 0 (r-(A+B)) with p|p <;> rw [p] <;> linarith
  · unfold wait at *
    simp only [edge];linarith

theorem fork_drop (u : Plan a M x y A P) (v : Plan b N y x B Q)
    (n : N) (e : (a.join b).lawful) (hw : 0 ≤ w) (hL : 0 ≤ L)
    (land : (a.join b).wait ≤ H)
    (reward : r ≤ max 0 (y-b.wait)) (d0 : 0 ≤ d) (dT : d ≤ T) (dH : d ≤ H)
    (profit : 0 < d → d ≤ y-w-L) :
    Plan ((a.join b).edge w) (M ∨ N) (w+H) L T
      (P+Q+y-d-max 0 (r-(T+B))) := by
  obtain ⟨_,_,a'⟩ := u
  have paid : (a.join b).c ≤ P+Q+y-(r-B) := by
    have k := reserve_left a' v.close n reward
    linarith
  obtain ⟨_,_,b'⟩ := v
  have ordinary := drop_left a' b' n
  have back : ((a.join b).edge w).wait ≤ w+H := by
    unfold wait at *
    simp only [edge];linarith
  rcases le_total r (T+B) with small|big
  · rw [max_eq_left (sub_nonpos.mpr small),sub_zero]
    rcases d0.eq_or_lt with hd|hd
    · rw [←hd,sub_zero]
      exact Plan.quiet (e.edge hw) (hd ▸ dT) (fun h => (h (.inr n)).elim)
        (fun _ => ordinary) (fun _ => back)
    · exact ⟨d,dT,outward a' b' n hL d0 dH (profit hd)⟩
  · rw [max_eq_right (sub_nonneg.mpr big)]
    refine Plan.quiet (e.edge hw) (d0.trans dT) (fun h => (h (.inr n)).elim) ?_ (fun _ => back)
    intro _
    change (a.join b).c ≤ _
    linarith

theorem fork_dry (u : Plan a M x y A P) (v : Plan b N y x B Q)
    (m : ¬M) (n : ¬N) (e : (a.join b).lawful) (hw : 0 ≤ w) (z : 0 ≤ T) :
    Plan ((a.join b).edge w) (M ∨ N) (w+H) L T (P+Q+w) := by
  have no : ¬(M ∨ N) := not_or.mpr ⟨m,n⟩
  apply Plan.quiet (e.edge hw) z _ (fun h => (no h).elim) (fun h => (no h).elim)
  exact fun _ => (min_le_right ..).trans (add_le_add (add_le_add u.normal v.normal) le_rfl)
end
end DD.Late
