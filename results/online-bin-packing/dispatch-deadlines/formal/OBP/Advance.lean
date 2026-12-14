import OBP.State

namespace OBP
open Multiset

private theorem splitItems {o : Bin} {u v : Multiset ℝ} (h : o.map Item.s = u + v) :
    ∃ a b : Bin, o = a + b ∧ a.map Item.s = u ∧ b.map Item.s = v := by
  classical
  induction u using Multiset.induction_on generalizing o with
  | empty => exact ⟨0,o,by simp,by simp,by simpa using h⟩
  | cons x u ih =>
    rw [cons_add] at h
    obtain ⟨z,hz,hx,hh⟩ := (map_eq_cons _ _ _ _).mpr h
    obtain ⟨a,b,he,ha,hb⟩ := ih hh
    exact ⟨z ::ₘ a,b, by rw [cons_add, ← he, cons_erase hz], by simp [ha,hx], hb⟩

theorem size_nonneg {xs : List Item} (h : Valid xs) (x : Item) (hx : x ∈ (xs : Bin)) :
    0 ≤ x.s := by
  change x ∈ xs at hx
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.2.2.2.1.le
    exact ih h.1 hx

theorem part_nonneg {xs : List Item} (h : Valid xs) {b : Bin}
    (hb : ∀ x ∈ b, x ∈ (xs : Bin)) : 0 ≤ vol b := by
  apply Multiset.sum_nonneg
  intro s hs
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hs
  exact size_nonneg h x (hb x hx)

/-- Version 2 transports the phase through actual bisection and stock
updates, carrying the cap and both potentials. -/
theorem State.advance {A : Online} {d : Plan} (w : State A d)
    (h : d.Bounds) (ph : d.Phases) (hj : 2 ≤ w.J) :
    ∃ z : State A d, vol (w.xs : Bin) ≤ vol (z.xs : Bin) ∧
      1 ≤ z.J ∧ w.P + d.gain ≤ z.P ∧ w.Q ≤ z.Q := by
  obtain ⟨L,E,U,V,k,hS,hk,hcap,hs,hm,hj',hp,hψ⟩ := ph _ w.g.start w.g.moves
  obtain ⟨ys,e,o,t,i,j,g,ht,hi,hj0,hc,hy,he,ho,hcov,hspan⟩ := w.g.finish hS
  obtain ⟨a,b,rfl,ha,hb⟩ := splitItems ho
  have ve : vol e = E.sum := congrArg Multiset.sum he
  have va : vol a = U.sum := congrArg Multiset.sum ha
  have vb : vol b = V.sum := congrArg Multiset.sum hb
  have cb : b.card = V.card := by rw [← hb, card_map]
  have e0 : 0 ≤ vol e := part_nonneg g.valid (by
    intro x hx; rw [hy]; simp [hx])
  have o0 : 0 ≤ vol (a+b) := part_nonneg g.valid (by
    intro x hx; rw [hy]; exact mem_add.mpr (.inr hx))
  have enough : (k:ℝ)*d.u ≤ vol w.s := by
    unfold J at hj
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) w.m.card) h.fee]
  obtain ⟨fill,f,hsplit,vd⟩ := tiny_split w.tiny h.pos enough
  have old (x : Item) (hx : x ∈ fill+f+w.m) := w.spans x (by rw [hsplit]; exact hx)
  have fit : Fits (e+fill) := by
    refine ⟨by rw [vol_add]; linarith,t,?_⟩
    intro x hx
    rcases mem_add.mp hx with hx|hx
    · exact hcov x hx
    obtain ⟨h1,h2⟩ := old x (by simp [hx])
    exact ⟨h1.trans ht, by linarith [g.lt]⟩
  let z : State A d := {
    xs := ys, l := i, u := j, g := g, B := w.B+1, past := e+fill+w.past
    bounded := by
      intro x hx
      change x ∈ (ys : Bin) at hx
      rw [hy] at hx
      rcases mem_add.mp hx with hx|hx
      · rcases mem_add.mp hx with hx|hx
        · exact w.bounded x hx
        exact hcap x.s (by rw [← he]; exact mem_map_of_mem _ hx)
      rcases mem_add.mp hx with hx|hx
      · rw [hs x.s (by rw [← ha]; exact mem_map_of_mem _ hx)]
        exact h.small
      exact h.med _ (hm x.s (by rw [← hb]; exact mem_map_of_mem _ hx))
    s := f+a, m := w.m+b
    partition := by rw [hy,w.partition,hsplit]; ac_rfl
    early := Pack.add fit w.early
    tiny := by
      intro x hx
      rcases mem_add.mp hx with hx|hx
      · exact w.tiny x (by rw [hsplit]; simp [hx])
      exact hs x.s (by rw [← ha]; exact mem_map_of_mem _ hx)
    medium := by
      intro x hx
      rcases mem_add.mp hx with hx|hx
      · exact w.medium x hx
      exact hm x.s (by rw [← hb]; exact mem_map_of_mem _ hx)
    spans := by
      intro x hx
      have hh : x ∈ fill+f+w.m ∨ x ∈ a+b := by
        simp only [mem_add] at hx ⊢
        tauto
      rcases hh with h|h
      · obtain ⟨h1,h2⟩ := old x h
        exact ⟨by linarith,by linarith⟩
      exact ⟨(hspan x h).1.trans hi,(hspan x h).2⟩ }
  have dj : z.J = w.J + (U.sum - k*d.u - (V.card:ℝ)*d.fee) := by
    simp only [z,J,vol_add,card_add,cb,va,hsplit,vd,Nat.cast_add]
    ring
  have dp : z.P = w.P + ((E.card:ℝ) - d.ρ - d.γ*(U.sum - k*d.u + V.sum)) := by
    simp only [z,P,vol_add,va,vb,hsplit,vd,hc,Nat.cast_add,Nat.cast_one]
    ring
  refine ⟨z,?_,by linarith only [hj,dj,hj'],by linarith only [dp,hp],?_⟩
  · change _ ≤ vol (ys : Bin)
    rw [hy,vol_add,vol_add]; linarith only [e0,o0]
  · unfold Q; rw [dp,dj]; linarith only [hψ]

end OBP
