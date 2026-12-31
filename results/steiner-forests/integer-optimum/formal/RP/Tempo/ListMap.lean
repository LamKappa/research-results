import RP.Tempo.Navigate
namespace Tempo
open QCode
variable {I : Type} {A B : I → Type} {m : Scale}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {l : (i:I) → List (A i)} {x : I → Word}

theorem Ready.liftBound (h : Ready m x l) {f : (i : I) → A i → B i}
    (hf : Ready m (fun a : Element l => atItem x a) (fun a => f a.i a.a)) :
    ∃ k : ℕ, ∀ i a, a ∈ l i → room m (f i a) ≤ (m.size (x i)+2)^k := by
  obtain ⟨k,hk⟩ := hf.use.bound h.children
  exact ⟨k,fun i a ha => hk ⟨i,a,ha⟩⟩

theorem fold_cons {α β : Type} (f : α → β) (l : List α) :
    l.foldr (fun a b => f a :: b) [] = l.map f := by
  induction l <;> simp [*]

theorem Ready.map (h : Ready m x l) (f : (i:I) → A i → B i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
       Refines m x y j → ∀ a : (i:J) → A (j i),
       Ready m y a → (∀ i,a i ∈ l (j i)) → Ready m y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (l i).map (f i)) := by
  have hh := body (Element.access x l) _ (Element.top x l) Element.mem
  obtain ⟨k,hk⟩ := h.liftBound (f:=f) hh
  let F := fun i (a : A i) (b : List (B i)) => f i a :: b
  let init := fun i => ([] : List (B i))
  have hb : Tame m x init l F := by
    have he := ((Small.refl (fun i => m.size (x i))).add (Small.const _ 2)).pow k
    have ht := h.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul he))
    apply Small.mono (ht.pull (Tail.i (l:=l)))
    intro t
    dsimp only [F,init]
    rw [fold_cons]
    refine (room.total m (x:=(m.size (x t.i)+2)^k) ?_).trans ?_
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact hk _ _ (t.sub.subset hb)
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ t.sub.length_le
  apply Ready.change (h.induct (Ready.nil m x B) hb ?_)
  · exact fun _ => fold_cons _ _
  intro J j y r a b ha hb hm
  exact (body r a ha hm).cons hb

theorem Ready.append {w : (i : I) → List (A i)} (h : Ready m x l) (k : Ready m x w) :
    Ready m x (fun i => l i ++ w i) := by
  apply Fast.thenDo (h.use.both k.use)
  apply Fast.atom .cat
  · intro i
    simp only [Op.effect,first_pair,rest_pair]
    induction l i <;> simp_all [pair,QCode.link]
  apply Small.mono (Small.refl _)
  intro i
  have aux {α : Type} [QCode α] (l r : List α) :
      word (l++r) = word l ++ word r := by
    induction l <;> simp_all [pair,QCode.link]
  simp only [aux,Scale.append,Scale.pairing]
  omega

end Tempo
