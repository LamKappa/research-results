import RP.SF167.TimeTranscript
namespace Tempo
open QCode

variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : Scale} {x : I → Word} {l : ∀ i,List (A i)} {n k : I → ℕ}
    {a : ∀ i,A i} {b : ∀ i,B i} {p : ∀ i,A i → Prop} {q : ∀ i,B i → Prop}

theorem Ready.unit (ha : Ready m x a) : Ready m x (fun i => [a i]) :=
  ha.cons (Ready.nil ..)

theorem Ready.subNat (hn : Ready m x n) (hk : Ready m x k) :
    Ready m x (fun i => n i-k i) := by
  apply Ready.ofNat
  refine ((hk.natLe hn).ite (hn.coe.subRat hk.coe) (Ready.fixed _ _ (0:ℚ))).change ?_
  intro i
  split
  next h => exact (Nat.cast_sub h).symm
  next h => rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]

theorem Ready.byList (hl : Ready m x l)
    (empty : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → (∀ i,l (j i)=[]) → Ready m y (fun i => b (j i)))
    (more : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (v : ∀ t,A (j t)) (w : ∀ t,List (A (j t))),
      Ready m y v → Ready m y w → (∀ i,l (j i)=v i::w i) → Ready m y (fun i => b (j i))) :
    Ready m x b := by
  apply hl.headOpt.byOption
  · exact fun r e => empty r fun i => List.head?_eq_none_iff.mp (e i)
  intro J j y r v hv he
  apply more r v _ hv (hl.tail.via r)
  intro i
  obtain ⟨w,hw⟩ := List.head?_eq_some_iff.mp (he i)
  rw [hw];rfl

theorem Capped.sum (ha : Capped m x p) (hb : Capped m x q) :
    Capped m x (fun i z => Sum.elim (p i) (q i) z) := by
  obtain ⟨u,hu,ha⟩ := ha
  obtain ⟨v,hv,hb⟩ := hb
  refine ⟨_,((Small.const _ (m.volume 0)).add hu).add ((Small.const _ (m.volume 1)).add hv),?_⟩
  intro i z h
  cases z with
  | inl a =>
    change m.size (0::word a) ≤ _
    rw [Scale.more]
    exact (Nat.add_le_add_left (ha _ _ h) _).trans (Nat.le_add_right ..)
  | inr b =>
    change m.size (1::word b) ≤ _
    rw [Scale.more]
    exact (Nat.add_le_add_left (hb _ _ h) _).trans (Nat.le_add_left ..)

theorem Capped.ofCode {f : ∀ i,A i → B i} (h : Capped m x q)
    (hf : ∀ i a,word (f i a)=word a) (hp : ∀ i a,p i a → q i (f i a)) :
    Capped m x p := by
  obtain ⟨s,hs,he⟩ := h
  refine ⟨s,hs,fun i a h => ?_⟩
  unfold room
  rw [← hf]
  exact he i _ (hp i a h)

end Tempo
