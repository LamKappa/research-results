import RP.SF167.TimeVisible
import RP.Tempo.Matrix
namespace Tempo
open QCode Finset Tickets
section
variable {α β : Type} [QCode α] [QCode β] [DecidableEq α] [DecidableEq β]

theorem next_selection (S : Finset α) (Y : Finset β) (f : β → Finset α)
    (k d n : ℕ) (j : Fin (series S (Y.image f) k d n).length) :
    let l := series S (Y.image f) k d n
    l.get j=Tickets.select S (charge d ((l.map (showOne Y f)).drop (j.val+1))) k d (Y.image f) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j with
    | mk j hj =>
      cases j with
      | zero =>
        simp only [series,List.get_eq_getElem,List.getElem_cons_zero,List.map_cons,List.drop_succ_cons,
          List.drop_zero,charge_eq]
      | succ j =>
        have h : j < (series S (Y.image f) k d n).length := by
          rw [series,List.length_cons] at hj;omega
        exact ih ⟨j,h⟩
end

variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)] [∀ i,Fintype (B i)]
    {m : Scale} {x : I → Word} {S : ∀ i, Finset (A i)}
    {r : ∀ i,A i → R67.Mask (B i)}

structure Paged (m : Scale) (x : I → Word) (z : ∀ i,List (Selection (A i))) : Prop where
  enum : Ready m x (fun i => List.finRange (z i).length)
  point : ∀ ⦃J : Type⦄ ⦃j : J → I⦄ ⦃y : J → Word⦄,Refines m x y j →
    ∀ k : ∀ t,Fin (z (j t)).length, Ready m y k →
    Offers m y (fun i => (z (j i)).get (k i))

theorem Ready.namedPages (hs : Ready m x S)
    (hy : Ready m x (fun i => (univ:Finset (B i))))
    (hf : CanCall m x (fun i => col (S i) (r i))) (k d : ℕ) :
    Paged m x (fun i => fast (S i) (r i) k d) := by
  have hl := hs.series hy hf k d
  have hc := hy.image (fun i => col (S i) (r i)) fun e a ha _ => hf e a ha
  constructor
  · have hr : Ready m x (fun i => List.range (fast (S i) (r i) k d).length) := by
      apply hl.range.change
      intro i
      rw [List.length_map];rfl
    exact hr.convert fun i => (tag_fin _).symm
  intro J j y q z hz
  have ht := (hl.via q).drop (hz.value.addNat (Ready.fixed m y 1))
  have hw := choose_words (hs.via q) (hc.via q) (ht.charge (2*d)) k (2*d)
  have he (i : J) := next_selection (S (j i)) (univ:Finset (B (j i)))
    (col (S (j i)) (r (j i))) k (2*d) (Tickets.steps (S (j i)).card d) (z i)
  dsimp only at he
  unfold fast fields
  simp_rw [he]
  exact hw

theorem Ready.channel {T : ∀ i, Selection (A i)}
    (hy : Ready m x (fun i => (univ:Finset (B i))))
    (hs : Offers m x T)
    (hf : CanCall m x (fun i => col (S i) (r i))) {a : ∀ i,A i} (ha : Ready m x a) :
    Ready m x (fun i => named (S i) (r i) (T i) (a i)) :=
  (hs.2.atValue ha).biUnion _ (fun q _ hv _ => (hf.via q).first (hy.via q) hv)

end Tempo
