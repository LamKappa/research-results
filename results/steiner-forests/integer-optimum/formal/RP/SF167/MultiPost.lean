import RP.SF167.MultiPanel
import RP.SF167.MultiWindow
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}
variable {X Y W : Finset V}


def Standalone (g : Net V E D) (a : I → Pouch D) (A : Finset I) (u : I → ℚ) :=
  ∃ F S, S ⊆ A ∧ (∀ i ∈ S, Known g a F i) ∧ p*g.bill F < ∑ i ∈ S, u i

theorem Panel.run (hc : Panel g a L u h x X c) (hs : witnessed g a S X)
    (hd : Disjoint L S) (hx : Pinned g H P.material x) (hy : y ∈ X)
    (hf : Disjoint S P.claims) :
    ∃ Q, Advance P Q (L ∪ S) x y ∧ S ⊆ Q.claims ∧
      charge u P Q ≤ (c - ∑ i ∈ S, u i) + h*joinsPaid P Q := by
  obtain ⟨R,hr,hw,hp⟩ := hc _ P hx
  have hd' : Disjoint S R.claims := (disjoint_union_right.mpr ⟨hf,hd.symm⟩).mono_right hr.only
  obtain ⟨Q,he,hq,hpay⟩ := post R u (hr.pin hx) hs hw hd'
  have hj : joinsPaid P Q = joinsPaid P R := by simp [joinsPaid,groups,he]
  refine ⟨Q,⟨he.symm ▸ hr.sub,?_,?_,?_⟩,?_,?_⟩
  · rw [hq]
    exact hr.keep.trans subset_union_left
  · rw [hq,← union_assoc]
    exact union_subset_union hr.only (Subset.refl _)
  · rw [he]; exact hw _ hy
  · rw [hq]; exact subset_union_right
  · rw [← charge_add u _ R _,hj]
    linarith only [hp,hpay]

def beginAt (g : Net V E D) (a : I → Pouch D) (H : Finset V) : Prefix g a H :=
  ⟨∅,∅,by simp,by simp⟩

omit [DecidableEq I] [DecidableEq V] [Fintype V] in
theorem starts (g : Net V E D) (a : I → Pouch D) (hx : x ∈ H) :
    Pinned g H (beginAt g a H).material x :=
  ⟨x,hx,g.walk_self _ _⟩

omit [DecidableEq I] in
theorem one_start (P : Prefix g a {x}) : groups P = 1 := by simp [groups,Net.spread]

theorem Panel.profit (hc : Panel g a L u h x X c) (hs : witnessed g a S X)
    (hd : Disjoint L S) (hy : y ∈ X)
    (hneg : c - (∑ i ∈ S, u i) < 0) : Standalone g a (L ∪ S) u := by
  let P := beginAt g a {x}
  obtain ⟨Q,hq,_,hp⟩ := hc.run hs hd (P:=P) (starts _ _ (mem_singleton_self _)) hy
    (disjoint_empty_right S)
  have he : joinsPaid P Q = 0 := by rw [joinsPaid,one_start,one_start]; simp
  have h0 : debit u P = 0 := by simp [debit,P,beginAt]
  have h1 : Q.claims ⊆ L ∪ S := by simpa [P,beginAt] using hq.only
  refine ⟨Q.material,Q.claims,h1,Q.serve,?_⟩
  rw [he,charge,h0,debit] at hp
  linarith only [hneg,hp]

theorem Panel.make (hc : Panel g a L u h x X c) (hs : witnessed g a S X)
    (hd : Disjoint L S) (hy : y ∈ X)
    (hleft : ∀ i ∈ S, Link g x (g.ask (a i center)).1 b)
    (hright : ∀ i ∈ S, Link g (g.ask (a i center)).1 y b)
    (ht : 0 ≤ t) :
    Standalone g a (L ∪ S) u ∨
      ∀ H, Arc g a H L u h b x y S (c - (∑ i ∈ S, u i) + t) := by
  by_cases hneg : c - (∑ i ∈ S, u i) < 0
  · exact .inl (hc.profit hs hd hy hneg)
  refine .inr fun H => ⟨add_nonneg (le_of_not_gt hneg) ht,hd,?_,hleft,hright⟩
  intro P hx hf
  obtain ⟨Q,hq,_,hv⟩ := hc.run hs hd hx hy hf
  exact ⟨Q,hq,by linarith only [hv,ht]⟩

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Standalone.allow (h : Standalone g a A u) (ha : A ⊆ B) : Standalone g a B u := by
  obtain ⟨F,S,hs,h'⟩ := h
  exact ⟨F,S,hs.trans ha,h'⟩

end
end R67.Parcel
