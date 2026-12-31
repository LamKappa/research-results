import RP.Tempo.Process
namespace Tempo
open QCode Finset
section
variable {α β : Type} [QCode α] [QCode β]
theorem link_map (f : α → β) (l : List α) (h : ∀ a, word (f a) = word a) :
    word (l.map f)=word l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,word_cons,word_cons,h,ih]

theorem tag_fin (n : ℕ) :
    word (List.finRange n)=word (List.range n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last,List.range_succ,pack_append,pack_append,link_map,ih]
    · rfl
    · intro a;rfl

omit [QCode α] in
theorem simpleRange (l : List α) :
    l.foldr (fun _ r => r ++ [r.length]) []=List.range l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih,List.length_range,List.length_cons,List.range_succ]

theorem coe_sort {S : Finset α} : S.attach.serial.map Subtype.val = S.serial := by
  apply recover
  · rw [List.pairwise_map]
    exact ascending _
  intro a
  simp
end

variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : Scale} {x : I → Word} {l : ∀ i,List (A i)}
    {S : ∀ i,Finset (A i)} {f : ∀ i,A i → B i}

theorem Ready.range (h : Ready m x l) : Ready m x (fun i => List.range (l i).length) := by
  have hs := h.lengthBound.add (Small.const _ 4)
  have hm := h.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul hs))
  have he : Tame m x (fun _ => ([] : List ℕ)) l (fun _ _ r => r ++ [r.length]) := by
    apply Tame.within hm
    intro i t ht
    rw [simpleRange]
    refine (room.total m (x:=(l i).length+4) ?_).trans ?_
    · intro a ha
      exact (natural_header _ _).trans (Nat.add_le_add_right
        ((List.mem_range.mp ha).le.trans ht.length_le) _)
    rw [List.length_range]
    exact Nat.mul_le_mul_right _ ht.length_le
  refine (h.induct (Ready.nil m x _) he ?_).change (fun _ => simpleRange _)
  intro J j y r _ _ _ hb _
  exact hb.append (hb.length.cons (Ready.nil ..))

theorem Ready.ids (h : Ready m x l) :
    Ready m x (fun i => (univ:Finset (Fin (l i).length))) := by
  have hn : Ready m x (fun i => List.finRange (l i).length) :=
    h.range.convert (fun _ => (tag_fin _).symm)
  exact hn.toSet.change fun i => by ext;simp

theorem Ready.members (h : Ready m x S) :
    Ready m x (fun i => (univ:Finset (↥(S i)))) := by
  apply h.convert
  intro i
  change word (S i).serial=word (univ : Finset (↥(S i))).serial
  rw [← Finset.attach_eq_univ,← coe_sort]
  exact link_map _ _ (fun _ => rfl)

theorem Ready.coerce {q : (i : I) → A i → Prop} {v : ∀ i,Subtype (q i)}
    (h : Ready m x v) : Ready m x (fun i => (v i).val) := h

theorem Ready.toSubtype {q : (i : I) → A i → Prop} {v : ∀ i,Subtype (q i)}
    (h : Ready m x (fun i => (v i).val)) : Ready m x v := h

theorem Ready.productSet [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]
    (h : Ready m x S) {T : ∀ i,Finset (B i)} (ht : Ready m x T) :
    Ready m x (fun i => S i ×ˢ T i) := by
  have hx := h.biUnion (fun i a => (T i).image (fun b => (a,b))) (fun r a ha _ =>
    (ht.via r).image _ (fun q _ hb _ => (ha.via q).zip hb))
  exact hx.change fun i => by apply Finset.ext; rintro ⟨a,b⟩; simp

variable [∀ i,Fintype (A i)]

theorem Ready.table (h : Ready m x (fun i => (univ : Finset (A i))))
    (hf : CanCall m x f) : Ready m x f :=
  h.serial.map f fun r a ha _ => hf r a ha

theorem Ready.readTable [∀ i,DecidableEq (A i)]
    (h : Ready m x (fun i => (univ : Finset (A i)))) (hf : Ready m x f)
    {a : ∀ i,A i} (ha : Ready m x a) :
    Ready m x (fun i => f i (a i)) := by
  have h₁ : Ready m x (fun i => (univ:Finset (A i)).serial.map (f i)) := hf
  apply (h₁.getOpt (h.serial.index ha)).unwrap
  intro i
  rw [List.getElem?_map,List.getElem?_idxOf (mem_serial.mpr (mem_univ _))]
  rfl

theorem Ready.function [∀ i,DecidableEq (A i)]
    (hf : Ready m x f) (h : Ready m x (fun i => (univ : Finset (A i)))) :
    CanCall m x f :=
  fun ⦃_ _ _⦄ r _ ha => (h.via r).readTable (hf.via r) ha
end Tempo
