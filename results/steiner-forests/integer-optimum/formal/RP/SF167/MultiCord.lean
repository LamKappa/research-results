import RP.SF167.MultiTouch
/-! A segment evaluated after arriving at its first port. A lower
band may have changed the prefix before the next segment is read. -/
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}


structure Arc (g : Net V E D) (a : I → Pouch D) (H : Finset V) (L : Finset I)
    (u : I → ℚ) (h b : ℚ) (x y : V) (S : Finset I) (c : ℚ) : Prop where
  nn : 0 ≤ c
  direct : Disjoint L S
  pay : ∀ P : Prefix g a H, Pinned g H P.material x → Disjoint S P.claims →
    ∃ Q, Advance P Q (L ∪ S) x y ∧ charge u P Q ≤ c + h*joinsPaid P Q
  left : ∀ i ∈ S, Link g x (g.ask (a i center)).1 b
  right : ∀ i ∈ S, Link g (g.ask (a i center)).1 y b

inductive Cord (g : Net V E D) (a : I → Pouch D) (H : Finset V) (L : Finset I)
    (u : I → ℚ) (h b : ℚ) : V → V → Finset I → ℚ → ℕ → Prop
  | empty (x : V) : Cord g a H L u h b x x ∅ 0 0
  | cons {x y z : V} {S T : Finset I} {c t : ℚ} {n : ℕ}
      (first : Arc g a H L u h b x y S c) (rest : Cord g a H L u h b y z T t n)
      (sep : Disjoint S T) : Cord g a H L u h b x z (S ∪ T) (c+t) (n+1)

theorem Arc.plain (g : Net V E D) (a : I → Pouch D) (H : Finset V) (L : Finset I)
    (u : I → ℚ) (hh : 0 ≤ h) (b : ℚ) (hc : 0 ≤ c) (hw : Link g x y c) :
    Arc g a H L u h b x y ∅ c := by
  refine ⟨hc,disjoint_empty_right _,?_,by simp,by simp⟩
  intro P _ _
  obtain ⟨Q,hq,hb⟩ := hw.use P u (g.walk_self _ x)
  exact ⟨Q,hq.allow (empty_subset _),hb.trans (le_add_of_nonneg_right (mul_nonneg hh hq.pay_nn))⟩

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Visible.sub (h : Visible P x S) (hs : S ⊆ T) : Visible P x T := by
  obtain ⟨i,hi,hp,hw⟩ := h
  exact ⟨i,hs hi,hp,hw⟩

theorem Cord.disjoint (h0 : Cord g a H L u h b x y S c n) : Disjoint L S := by
  induction h0 with
  | empty => exact disjoint_empty_right _
  | cons h _ _ ih => exact disjoint_union_right.mpr ⟨h.direct,ih⟩

/-- The last currently reachable occurrence can be found on the current
band alone. The statement is about the prefix before paying for the jump. -/
theorem Cord.last (hc : Cord g a H L u h b x y S c n) (he : Visible P w S) :
    ∃ z T t m, T ⊆ S ∧ t ≤ c ∧ m < n ∧ Cord g a H L u h b z y T t m ∧
      (¬Visible P w T) ∧ ∃ v, g.walk P.material w v ∧ Link g v z b := by
  induction hc with
  | empty => simp [Visible] at he
  | @cons x l y S T c t n h hr _ ih =>
    by_cases hv : Visible P w T
    · obtain ⟨z,B,a,k,hb,h1,h2,h3⟩ := ih hv
      exact ⟨z,B,a,k,hb.trans subset_union_right,
        h1.trans (le_add_of_nonneg_left h.nn),Nat.lt_succ_of_lt h2,h3⟩
    · obtain ⟨i,hi,hp,hw⟩ := he
      have hi' := (mem_union.mp hi).resolve_right (fun hi => hv ⟨_,hi,hp,hw⟩)
      exact ⟨l,T,t,n,subset_union_right,le_add_of_nonneg_left h.nn,Nat.lt_succ_self _,
        hr,hv,_,hw,h.right _ hi'⟩

end
end R67.Parcel
