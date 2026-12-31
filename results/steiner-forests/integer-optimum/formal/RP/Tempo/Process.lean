import RP.Tempo.Index
import RP.Tempo.Series
namespace Tempo
open QCode Finset Function

variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : Scale} {x : I → Word} {l : ∀ i,List (A i)}
    {v : ∀ i,B i} {f : ∀ i,A i → B i → B i} {w : ∀ i,B i → B i}

theorem Ready.steps (h : Ready m x l) (hv : Ready m x v)
    (hr : Tame m x v l f)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (a : (i:J) → A (j i)) (b : (i:J) → B (j i)),
      Ready m y a → Ready m y b →
      (∀ i,∃ t,a i::t <:+ l (j i) ∧ b i=t.foldr (f (j i)) (v (j i))) →
      Ready m y (fun i => f (j i) (a i) (b i))) :
    Ready m x (fun i => (l i).foldr (f i) (v i)) :=
  h.fold hv hr (body (Turn.access ..) _ _ (Turn.top ..) (Turn.bottom ..)
    (fun t => ⟨t.t,t.sub,rfl⟩))

theorem fold_it {α β : Type} (w : β → β) (v : β) (l : List α) :
    l.foldr (fun _ => w) v = w^[l.length] v := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih,List.length_cons,iterate_succ_apply']

theorem Ready.repeat (h : Ready m x l) (hv : Ready m x v)
    {n : I → ℕ} (hn : Small (fun i => m.size (x i)) n)
    (hr : ∀ i r, r ≤ (l i).length → room m ((w i)^[r] (v i)) ≤ n i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (b : (i:J) → B (j i)),
      Ready m y b →
      (∀ i,∃ r < (l (j i)).length,b i=(w (j i))^[r] (v (j i))) →
      Ready m y (fun i => w (j i) (b i))) :
    Ready m x (fun i => (w i)^[(l i).length] (v i)) := by
  have hb : Tame m x v l (fun i _ => w i) := by
    apply Small.mono (hn.pull (Tail.i (l:=l)))
    intro t
    dsimp only
    rw [fold_it]
    exact hr t.i _ t.sub.length_le
  refine (h.steps hv hb ?_).change (fun _ => fold_it ..)
  intro J j y r _ b _ ht hh
  refine body r b ht ?_
  intro i
  obtain ⟨l,he,hb⟩ := hh i
  rw [fold_it] at hb
  exact ⟨l.length,he.length_le,hb⟩

omit [(i : I) → QCode (A i)] in
theorem Tame.within {n : I → ℕ} (hn : Small (fun i => m.size (x i)) n)
    (he : ∀ i t,t <:+ l i → room m (t.foldr (f i) (v i)) ≤ n i) :
    Tame m x v l f := (hn.pull (Tail.i (l:=l))).mono (fun t => he t.i _ t.sub)

theorem ready_domain {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    [∀ i,Fintype (A i)] (m : Scale) (x : I → Word)
    (h : Ready m x (fun i => (univ:Finset (A i)))) :
    ∃ n : I → ℕ, Small (fun i => m.size (x i)) n ∧
    ∀ i (T : Finset (A i)),room m T ≤ n i :=
  ⟨_,h.space.mul ((Small.const _ 4).add ((Small.const _ 2).mul h.space)),
    fun _ _ => smaller_set m (subset_univ _)⟩
end Tempo
