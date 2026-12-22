import RP.SF167.MultiCord
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}

structure Note (I : Type) where
  keys : Finset I
  price : ℚ

variable {l r : List (Note I)} {d : Note I}


def allKeys : List (Note I) → Finset I
  | [] => ∅
  | n::s => n.keys ∪ allKeys s
def price (s : List (Note I)) : ℚ := (s.map Note.price).sum
omit [DecidableEq I] in
@[simp] theorem price_empty : price ([] : List (Note I)) = 0 := rfl
omit [DecidableEq I] in
@[simp] theorem price_cons (d : Note I) (s : List (Note I)) :
    price (d::s) = d.price + price s := by simp [price]
omit [DecidableEq I] in
theorem price_join (l r : List (Note I)) :
    price (l ++ r) = price l + price r := by simp [price]

theorem keys_join (l r : List (Note I)) : allKeys (l ++ r) = allKeys l ∪ allKeys r := by
  induction l with
  | nil => simp [allKeys]
  | cons v l ih => simp [allKeys,ih,union_assoc]

/-- A witness of two equal keys is charged only on the closed interval
between them. Replacing this interval cannot create another key. -/
def Spaced (b : ℚ) (l : List (Note I)) :=
  ∀ P d M e R, l = P ++ d::(M ++ e::R) → ¬Disjoint d.keys e.keys →
    2*b ≤ price (d::M) + e.price

omit [DecidableEq I] in
theorem Spaced.tail (hs : Spaced b (l ++ r)) : Spaced b r := by
  intro P d M e R he hd
  exact hs (l ++ P) d M e R (by rw [he,List.append_assoc]) hd

omit [DecidableEq I] in
theorem Spaced.drop (hs : Spaced b (d::l)) : Spaced b l :=
  Spaced.tail (l:=[d]) hs

inductive Tape (g : Net V E D) (a : I → Pouch D) (H : Finset V) (L : Finset I)
    (u : I → ℚ) (h b : ℚ) : V → V → List (Note I) → Prop
  | nil (x : V) : Tape g a H L u h b x x []
  | push {x y z : V} {d : Note I} {l : List (Note I)}
      (first : Arc g a H L u h b x y d.keys d.price)
      (cont : Tape g a H L u h b y z l) : Tape g a H L u h b x z (d::l)

theorem Tape.drop_hit (ht : Tape g a H L u h b x y l) (hi : i ∈ allKeys l) :
    ∃ M e r z, l = M ++ e::r ∧ i ∈ e.keys ∧
      Link g (g.ask (a i center)).1 z b ∧ Tape g a H L u h b z y r := by
  induction ht with
  | nil => simp [allKeys] at hi
  | @push x v y d l hc ht ih =>
    rw [allKeys] at hi
    rcases mem_union.mp hi with h'|h'
    · exact ⟨[],d,l,v,rfl,h',hc.right _ h',ht⟩
    · obtain ⟨M,e,r,z,he,ha⟩ := ih h'
      exact ⟨d::M,e,r,z,by simp [he],ha⟩

theorem clean {l : List (Note I)} {x y : V} (hb : 0 ≤ b) (hh : 0 ≤ h) (ht : Tape g a H L u h b x y l)
    (hs : Spaced b l) :
    ∃ S ⊆ allKeys l, ∃ c ≤ price l, ∃ n, Cord g a H L u h b x y S c n := by
  by_cases hz : l=[]
  · subst l
    cases ht
    exact ⟨∅,Subset.refl _,_,le_rfl,_,.empty _⟩
  cases ht with
  | nil => contradiction
  | @push x v y d l hc he =>
    by_cases h0 : Disjoint d.keys (allKeys l)
    · obtain ⟨S,hS,c,hprice,n,hr⟩ := clean hb hh he hs.drop
      rw [allKeys,price_cons]
      exact ⟨_,union_subset_union (Subset.refl _) hS,_,add_le_add le_rfl hprice,
        _,.cons hc hr (h0.mono_right hS)⟩
    · obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp h0
      obtain ⟨M,e,r,z,heq,hkey,hjump,ht'⟩ := he.drop_hit hi'
      have low := hs [] d M e r (by simp [heq]) (fun ha => disjoint_left.mp ha hi hkey)
      have hs' : Spaced b r := by
        apply Spaced.tail (l:=d::(M ++ [e]))
        simpa [heq] using hs
      obtain ⟨T,hT,t,hprice,n,hr⟩ := clean hb hh ht' hs'
      have step := Arc.plain g a H L u hh b (add_nonneg hb hb) ((hc.left _ hi).compose hjump)
      rw [heq,allKeys,keys_join,allKeys]
      refine ⟨∅ ∪ T,union_subset (empty_subset _)
        (hT.trans (subset_union_right.trans (subset_union_right.trans subset_union_right))),
        (b+b)+t,?_,n+1,.cons step hr (disjoint_empty_left _)⟩
      rw [price_cons,price_join,price_cons]
      rw [price_cons] at low
      linarith only [low,hprice]
termination_by l.length
decreasing_by
  all_goals simp_all only [List.length_cons,List.length_append]
  all_goals omega

end
end R67.Parcel
