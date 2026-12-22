import RP.SF167.TimeChoose
import RP.SF167.SyncShort


/-! Process -/
namespace Tempo.Joint
open QCode Finset Function
variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : I → Scale} {x : I → Word} {l : ∀ i,List (A i)}
    {v : ∀ i,B i} {f : ∀ i,A i → B i → B i} {w : ∀ i,B i → B i}

theorem Ready.steps (h : Ready m x l) (hv : Ready m x v)
    (hr : Tame m x v l f)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (a : (i:J) → A (j i)) (b : (i:J) → B (j i)),
      Ready (m ∘ j) y a → Ready (m ∘ j) y b →
      (∀ i,∃ t,a i::t <:+ l (j i) ∧ b i=t.foldr (f (j i)) (v (j i))) →
      Ready (m ∘ j) y (fun i => f (j i) (a i) (b i))) :
    Ready m x (fun i => (l i).foldr (f i) (v i)) :=
  h.fold hv hr (body (Turn.access ..) _ _ (Turn.top ..) (Turn.bottom ..)
    (fun t => ⟨t.t,t.sub,rfl⟩))

theorem Ready.repeat (h : Ready m x l) (hv : Ready m x v)
    {n : I → ℕ} (hn : Small (fun i => (m i).size (x i)) n)
    (hr : ∀ i r, r ≤ (l i).length → room (m i) ((w i)^[r] (v i)) ≤ n i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (b : (i:J) → B (j i)),
      Ready (m ∘ j) y b →
      (∀ i,∃ r < (l (j i)).length,b i=(w (j i))^[r] (v (j i))) →
      Ready (m ∘ j) y (fun i => w (j i) (b i))) :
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
theorem Tame.within {n : I → ℕ} (hn : Small (fun i => (m i).size (x i)) n)
    (he : ∀ i t,t <:+ l i → room (m i) (t.foldr (f i) (v i)) ≤ n i) :
    Tame m x v l f := (hn.pull (Tail.i (l:=l))).mono (fun t => he t.i _ t.sub)

theorem ready_domain {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    [∀ i,Fintype (A i)] (m : I → Scale) (x : I → Word)
    (h : Ready m x (fun i => (univ:Finset (A i)))) :
    ∃ n : I → ℕ, Small (fun i => (m i).size (x i)) n ∧
    ∀ i (T : Finset (A i)),room (m i) T ≤ n i :=
  ⟨_,h.space.mul ((Small.const _ 4).add ((Small.const _ 2).mul h.space)),
    fun _ _ => smaller_set _ (subset_univ _)⟩
end Tempo.Joint


/-! Domain -/
namespace Tempo.Joint
open QCode Finset
section
variable {α β : Type} [QCode α] [QCode β]
end
variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : I → Scale} {x : I → Word} {l : ∀ i,List (A i)}
    {S : ∀ i,Finset (A i)} {f : ∀ i,A i → B i}

theorem Ready.range (h : Ready m x l) : Ready m x (fun i => List.range (l i).length) := by
  have hs := h.lengthBound.add (Small.const _ 4)
  have hm := h.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul hs))
  have he : Tame m x (fun _ => ([] : List ℕ)) l (fun _ _ r => r ++ [r.length]) := by
    apply Tame.within hm
    intro i t ht
    rw [simpleRange]
    refine (room.total _ (x:=(l i).length+4) ?_).trans ?_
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
end Tempo.Joint


/-! Range -/
namespace Tempo.Joint
open Finset QCode
def Capped {I : Type} (m : I → Scale) (x : I → Word) {A : I → Type} [∀ i,QCode (A i)]
    (p : ∀ i,A i → Prop) :=
  ∃ n : I → ℕ,Small (fun i => (m i).size (x i)) n ∧ ∀ i a,p i a → room (m i) a ≤ n i
variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : I → Scale} {x : I → Word} {p : ∀ i,A i → Prop} {q : ∀ i,B i → Prop}
    {r : ∀ i,A i → Prop} {a : ∀ i,A i} {l : ∀ i,List (A i)}
    {S : ∀ i,Finset (A i)} {n : I → ℕ}
namespace Capped

theorem shrink (h : Capped m x p) (he : ∀ i b,r i b → p i b) :
    Capped m x r :=
  let ⟨n,hn,hp⟩ := h
  ⟨n,hn,fun i b h => hp i b (he i b h)⟩

theorem pair (hp : Capped m x p) (hq : Capped m x q) :
    Capped m x (fun i (w : A i × B i) => p i w.1 ∧ q i w.2) := by
  obtain ⟨u,hu,ha⟩ := hp
  obtain ⟨v,hv,hb⟩ := hq
  refine ⟨_,((Small.const _ 4).add ((Small.const _ 2).mul hu)).add hv,?_⟩
  intro i w hw
  exact (room.pair_le _ w.1 w.2).trans (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ha i w.1 hw.1)) _) (hb i w.2 hw.2))

theorem list (hp : Capped m x p) (hn : Small (fun i => (m i).size (x i)) n) :
    Capped m x (fun i (l : List (A i)) => l.length ≤ n i ∧ ∀ a ∈ l,p i a) := by
  obtain ⟨u,hu,ha⟩ := hp
  exact ⟨_,hn.mul ((Small.const _ 4).add ((Small.const _ 2).mul hu)),
     fun i t h => (room.total _ (l:=t) (x:=u i) (fun a he => ha i a (h.2 a he))).trans
       (Nat.mul_le_mul_right _ h.1)⟩

theorem sets (hp : Capped m x p) (hn : Small (fun i => (m i).size (x i)) n) :
    Capped m x (fun i (l : Finset (A i)) => l.card ≤ n i ∧ ∀ a ∈ l,p i a) := by
  obtain ⟨u,hu,ha⟩ := hp.list hn
  exact ⟨u,hu,fun i t h => ha i t.serial ⟨(length_serial _).le.trans h.1,
    fun _ he => h.2 _ (mem_serial.mp he)⟩⟩

theorem tape (h : Ready m x l) : Capped m x (fun i v => v ∈ l i) :=
  ⟨_,h.space,fun _ _ he => room.member _ he⟩

theorem items (h : Ready m x S) : Capped m x (fun i v => v ∈ S i) :=
  ⟨_,h.space,fun i _ he => room.member _ (l:=(S i).serial) (mem_serial.mpr he)⟩

theorem uni [∀ i,Fintype (A i)] (h : Ready m x (fun i => (univ : Finset (A i)))) :
    Capped m x (fun i (_ : A i) => True) :=
  (items h).shrink fun _ _ _ => mem_univ _

theorem field [∀ i,Fintype (A i)] (h : Ready m x (fun i => (univ : Finset (A i)))) :
    Capped m x (fun i (_ : Finset (A i)) => True) :=
  let ⟨u,hu,ha⟩ := ready_domain m x h
  ⟨u,hu,fun i b _ => ha i b⟩

theorem table [∀ i,Fintype (A i)] (h : Ready m x (fun i => (univ : Finset (A i))))
    (hq : Capped m x q) : Capped m x (fun i (f : A i → B i) => ∀ a,q i (f a)) := by
  obtain ⟨u,hu,ha⟩ := hq.list h.serial.lengthBound
  refine ⟨u,hu,fun i f he => ha i ((univ : Finset (A i)).serial.map f) ⟨?_,?_⟩⟩
  · exact (List.length_map ..).le
  intro v hv
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
  exact he _

theorem chart {d : I → Chart} (hd : Small (fun i => (m i).size (x i)) (fun i => (d i).bits)) :
    Capped m x (fun i (v:ℚ) => (d i).accepts (m i) v) :=
  ⟨_,(Small.const _ 6).add ((Small.const _ 4).mul hd),fun _ _ h => h.room_le⟩
omit [∀ i,QCode (A i)] in
theorem tame {f : ∀ i,A i → B i → B i} {v : ∀ i,B i}
    (h : Capped m x q)
    (he : ∀ i t,t <:+ l i → q i (t.foldr (f i) (v i))) :
    Tame m x v l f :=
  let ⟨_,hu,ha⟩ := h
  Tame.within hu (fun i t ht => ha i _ (he i t ht))

theorem iterations {f : ∀ i,B i → B i} {v : ∀ i,B i}
    (h : Capped m x q) (hl : Ready m x l) (hv : Ready m x v)
    (he : ∀ i t,t ≤ (l i).length → q i ((f i)^[t] (v i)))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (b : (i:J) → B (j i)),
      Ready (m ∘ j) y b → (∀ i,q (j i) (b i)) → Ready (m ∘ j) y (fun i => f (j i) (b i))) :
    Ready m x (fun i => (f i)^[(l i).length] (v i)) := by
  obtain ⟨_,hu,ha⟩ := h
  apply hl.repeat hv hu (fun i t ht => ha i _ (he i t ht))
  intro J j y r b hb hq
  refine body r b hb ?_
  intro i
  obtain ⟨t,ht,hb⟩ := hq i
  rw [hb]
  exact he _ _ ht.le
end Capped
end Tempo.Joint


/-! Choose -/
namespace Tempo.Joint
open Finset QCode R67
variable {I : Type} {A B : I → Type}
  [∀ i,QCode (A i)] [∀ i,QCode (B i)]
  {m : I → Scale} {x : I → Word} {v : ∀ i, B i}
  {u : ∀ i,Option (A i)} {a : ∀ i,A i} {l : ∀ i,List (A i)}

theorem Ready.byOption (hu : Ready m x u)
    (hn : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      (∀ i, u (j i)=Option.none) → Ready (m ∘ j) y (fun i => v (j i)))
    (hs : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ i,A (j i),Ready (m ∘ j) y a → (∀ i,u (j i)=Option.some (a i)) →
      Ready (m ∘ j) y (fun i => v (j i))) :
    Ready m x v := by
  apply hu.singleOpt.cases
  · let p := fun i => (u i).isSome=true
    have hr : Refines m x (fun t : Subtype p => x t.val) Subtype.val := Fast.self ..
    exact hs hr _ ((hu.via hr).unbox fun t => t.property)
      (fun t => (Option.some_get t.property).symm)
  let p := fun i => ¬(u i).isSome=true
  have hr : Refines m x (fun t : Subtype p => x t.val) Subtype.val := Fast.self ..
  apply hn hr
  intro t
  have := t.property
  cases he : u t.val with
  | none => rfl
  | some z => simp [p,he] at this
section
variable {α : Type}
end

theorem Ready.least (hl : Ready m x l) {f : ∀ i,A i → ℚ} (hc : CanCall m x f) :
    Ready m x (fun i => firstMin (f i) (l i)) := by
  have hb : Tame m x (fun _ => Option.none) l (fun i => minStep (f i)) := by
    apply Tame.within ((Small.const _ 6).add hl.space)
    intro i t ht
    rw [min_eq]
    exact (pick_size (m i) _ _).trans (Nat.add_le_add
      (by cases m i <;> decide) (room.part _ ht))
  refine (hl.induct (Ready.none ..) hb ?_).change (fun _ => min_eq ..)
  intro J j y r a b ha hb _
  apply hb.byOption
  · intro U u y' t he
    exact (ha.via t).some.change fun i => by rw [he];rfl
  intro U u y' t c hv he
  have hw := hc (r.comp t) _ (ha.via t)
  have hr := hc (r.comp t) _ hv
  exact ((hw.ratLe hr).ite (ha.via t).some hv.some).change fun i => by rw [he];rfl
end Tempo.Joint
