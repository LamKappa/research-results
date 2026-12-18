import RP.Tempo.SyncFold


/-! Branch -/
namespace Tempo.Joint
open QCode
open scoped Classical
theorem measured_test {I : Type} {m : I → Scale} (s : I → ℕ) (p : I → Prop) :
    Measured s m (fun i => test (p i)) := by
  refine (Small.const s 8).mono ?_
  intro i
  dsimp only
  by_cases hp : p i
  · rw [test_yes hp,Scale.more,Scale.empty]
    cases m i <;> decide
  rw [test_no hp,Scale.more,Scale.empty]
  cases m i <;> decide

def Judge {I : Type} (m : I → Scale) (x : I → Word) (p : I → Prop) :=
  Fast m x (fun i => test (p i))
variable {I J : Type} {A : I → Type} {m : I → Scale} [∀ i,QCode (A i)]
    {x : I → Word} {y : J → Word} {p q : I → Prop} {j : J → I}
    {v z : (i:I) → A i}
namespace Judge

theorem use (h : Judge m x p) : Fast m x (fun i => test (p i)) := h

theorem via (h : Judge m x p) (a : Refines m x y j) : Judge (m ∘ j) y (fun i => p (j i)) :=
  a.get.thenDo (h.use.pull j)

theorem restrict (h : Judge m x p) (q : I → Prop) :
    Judge (fun t => m t.val) (fun i : Subtype q => x i) (fun i => p i) := h.use.lift

theorem fixed (m : I → Scale) (x : I → Word) (p : Prop) : Judge m x (fun _ => p) :=
  Fast.fixed _ _ _

theorem iff (h : Judge m x p) (hx : ∀ i,p i ↔ q i) : Judge m x q :=
  h.use.change fun i => congrArg test (propext (hx i))

theorem split (h : Judge m x p) {w : I → Word}
    (a : Fast (fun t => m t.val) (fun i : Subtype p => x i) (fun i => w i))
    (b : Fast (fun t => m t.val) (fun i : Subtype (fun i => ¬p i) => x i) (fun i => w i)) :
    Fast m x w := Fast.casesOn (p:=p) (y:=w) (h.use.change fun _ => (flag_eq _).symm) a b

theorem cases (h : Judge m x p)
    (a : Ready (fun t => m t.val) (fun i : Subtype p => x i) (fun i => v i))
    (b : Ready (fun t => m t.val) (fun i : Subtype (fun i => ¬p i) => x i) (fun i => v i)) :
    Ready m x v := h.split (w:=fun i => word (v i)) a b

theorem ite [DecidablePred p] (h : Judge m x p) (a : Ready m x v) (b : Ready m x z) :
    Ready m x (fun i => if p i then v i else z i) := by
  apply h.cases
  · exact (a.pull _).change (fun i => (ite_eq_left i.property).symm)
  · exact (b.pull _).change (fun i => (ite_eq_right i.property).symm)

theorem neg (h : Judge m x p) : Judge m x (fun i => ¬p i) := by
  apply h.split (w:=fun i => test (¬p i))
  · exact (Fast.fixed _ _ [0]).change fun i => (test_no (not_not.mpr i.property)).symm
  · exact (Fast.fixed _ _ [1]).change fun i => (test_yes i.property).symm

theorem and (h : Judge m x p) (g : Judge m x q) : Judge m x (fun i => p i ∧ q i) := by
  apply h.split (w:=fun i => test (p i ∧ q i))
  · exact (g.use.pull _).change fun i => by simp only [i.property,true_and]
  · exact (Fast.fixed _ _ [0]).change fun i => (test_no (fun he => i.property he.1)).symm

theorem or (h : Judge m x p) (g : Judge m x q) : Judge m x (fun i => p i ∨ q i) :=
  (h.neg.and g.neg).neg.iff fun i => by tauto
end Judge

theorem Fast.lex {y : I → Word} (h : Fast m x y) {z : I → Word} (g : Fast m x z) :
    Judge m x (fun i => y i ≤ z i) :=
  (h.both g).thenDo (Fast.atom .lex (fun _ => tagged ..) (by intro i;simp only [Op.effect,first_pair,rest_pair,flag_eq])
    (measured_test ..))

theorem Ready.eq (h : Ready m x v) (g : Ready m x z) :
    Judge m x (fun i => v i = z i) :=
  ((h.use.lex g.use).and (g.use.lex h.use)).iff (fun _ => le_antisymm_iff.symm.trans sep.eq_iff)

theorem Ready.ne (h : Ready m x v) (g : Ready m x z) :
    Judge m x (fun i => v i ≠ z i) :=
  (h.eq g).neg
end Tempo.Joint


/-! ListMap -/
namespace Tempo.Joint
open QCode
variable {I : Type} {A B : I → Type} {m : I → Scale}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {l : (i:I) → List (A i)} {x : I → Word}

theorem Ready.liftBound (h : Ready m x l) {f : (i : I) → A i → B i}
    (hf : Ready (m ∘ Element.i) (fun a : Element l => atItem x a) (fun a => f a.i a.a)) :
    ∃ k : ℕ, ∀ i a, a ∈ l i → room (m i) (f i a) ≤ ((m i).size (x i)+2)^k := by
  obtain ⟨k,hk⟩ := hf.use.bound h.children
  exact ⟨k,fun i a ha => hk ⟨i,a,ha⟩⟩

theorem Ready.map (h : Ready m x l) (f : (i:I) → A i → B i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
       Refines m x y j → ∀ a : (i:J) → A (j i),
       Ready (m ∘ j) y a → (∀ i,a i ∈ l (j i)) → Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (l i).map (f i)) := by
  have hh := body (Element.access x l) _ (Element.top x l) Element.mem
  obtain ⟨k,hk⟩ := h.liftBound (f:=f) hh
  let F := fun i (a : A i) (b : List (B i)) => f i a :: b
  let init := fun i => ([] : List (B i))
  have hb : Tame m x init l F := by
    have he := ((Small.refl (fun i => (m i).size (x i))).add (Small.const _ 2)).pow k
    have ht := h.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul he))
    apply Small.mono (ht.pull (Tail.i (l:=l)))
    intro t
    dsimp only [F,init]
    rw [fold_cons]
    refine (room.total _ (x:=((m t.i).size (x t.i)+2)^k) ?_).trans ?_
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
  apply Fast.atom .cat (fun _ => tagged ..)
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
end Tempo.Joint


/-! Collect -/
namespace Tempo.Joint
open QCode
variable {I : Type} {A : I → Type} {m : I → Scale}
    [∀ i,QCode (A i)] {l : (i:I) → List (A i)} {x : I → Word}

theorem Tame.sub (h : Ready m x l) (f : (i : I) → A i → List (A i) → List (A i))
    (hc : ∀ i t,(List.foldr (f i) [] t).length ≤ t.length)
    (hs : ∀ i t, List.foldr (f i) [] t ⊆ t) :
    Tame m x (fun _ => []) l f := by
  have ht := h.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul h.space))
  apply Small.mono (ht.pull (Tail.i (l:=l)))
  intro t
  exact (room.total _ (x:=room (m t.i) (l t.i)) fun _ ha =>
    room.member _ (t.sub.subset (hs _ t.t ha))).trans
      (Nat.mul_le_mul_right _ ((hc t.i t.t).trans (t.sub.length_le)))
section
variable {α : Type} (p : α → Prop) [DecidablePred p]
end

theorem Ready.filter (h : Ready m x l) (p : ∀ i,A i → Prop) [∀ i,DecidablePred (p i)]
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
       Refines m x y j → ∀ a : (i:J) → A (j i),
       Ready (m ∘ j) y a → (∀ i,a i ∈ l (j i)) → Judge (m ∘ j) y (fun i => p (j i) (a i))) :
    Ready m x (fun i => (l i).filter (fun a => decide (p i a))) := by
  have hb := Tame.sub h (fun i => retain (p i))
    (by intro i t;rw [retained];exact List.filter_sublist.length_le)
    (by intro i t;rw [retained];exact List.filter_sublist.subset)
  apply Ready.change (h.induct (Ready.nil m x A) hb ?_)
  · exact fun _ => retained .. 
  intro J j y r a b ha hb hm
  exact (body r a ha hm).ite (ha.cons hb) hb

theorem Ready.isEmpty (h : Ready m x l) : Judge m x (fun i => l i = []) :=
  h.eq (Ready.nil m x A)

theorem Ready.mem {v : ∀ i,A i} (h : Ready m x v) (hl : Ready m x l) :
    Judge m x (fun i => v i ∈ l i) := by
  classical
  have hs := hl.filter (fun i a => a=v i) fun r _ ha _ => ha.eq (h.via r)
  apply hs.isEmpty.neg.iff
  intro i
  constructor
  · intro hne
    by_contra hn
    apply hne
    rw [List.eq_nil_iff_forall_not_mem]
    intro a ha
    have := (List.mem_filter.mp ha).2
    exact hn ((of_decide_eq_true this) ▸ (List.mem_filter.mp ha).1)
  intro hm he
  have hmem : v i ∈ (l i).filter (fun a => decide (a=v i)) :=
    List.mem_filter.mpr ⟨hm,decide_eq_true rfl⟩
  simp [he] at hmem

theorem Ready.headD {v : ∀ i,A i} (hl : Ready m x l) (h : Ready m x v) :
    Ready m x (fun i => (l i).headD (v i)) := by
  apply hl.isEmpty.cases
  · exact (h.pull _).change (fun i => by simp [i.property])
  · let p := fun i => l i ≠ []
    have h' := hl.pull (Subtype.val (p:=p))
    apply h'.use.thenDo
    apply Fast.atom .firstField (fun _ => list_tag _)
    · intro i
      have he : l i.val ≠ [] := i.property
      cases heq : l i.val with
      | nil => exact (he heq).elim
      | cons a t => simp [Op.effect,heq]
    apply Small.mono (Small.refl _)
    intro i
    have he : l i.val ≠ [] := i.property
    dsimp only
    cases heq : l i.val with
    | nil => exact (he heq).elim
    | cons a t => exact room.letter _ a t
end Tempo.Joint


/-! Insertion -/
namespace Tempo.Joint
open QCode Finset
section
variable {α : Type} [QCode α]
end
variable {I : Type} {A : I → Type} {m : I → Scale}
    [∀ i,QCode (A i)] {l : (i:I) → List (A i)} {x : I → Word}
    {v w : (i:I) → A i} {S : (i:I) → Finset (A i)}

theorem Ready.earlier (h : Ready m x v) (g : Ready m x w) :
    Judge m x (fun i => word (v i)<word (w i)) :=
   (g.use.lex h.use).neg.iff (fun _ => not_le)

theorem Ready.put (h : Ready m x v) (hl : Ready m x l) :
    Ready m x (fun i => Tempo.put (v i) (l i)) := by
  have hl₁ := hl.filter (fun i a => word a < word (v i)) (fun r _ ha _ => ha.earlier (h.via r))
  have hl₂ := hl.filter (fun i a => word (v i) < word a) (fun r _ ha _ => (h.via r).earlier ha)
  exact hl₁.append (h.cons hl₂)

theorem Ready.serial (h : Ready m x S) : Ready m x (fun i => (S i).serial) := h

theorem Ready.toSet [∀ i,DecidableEq (A i)] (h : Ready m x l) :
    Ready m x (fun i => (l i).toFinset) := by
  have hb := Tame.sub h (fun _ => Tempo.put)
    (by intro i t;rw [put_list,length_serial];exact List.toFinset_card_le _)
    (by intro i t a;rw [put_list,mem_serial];exact List.mem_toFinset.mp)
  have ha := h.induct (Ready.nil m x A) hb (fun _ _ _ hv hw _ => hv.put hw)
  have he := ha.change (fun i => put_list (l i))
  exact he
end Tempo.Joint


/-! Sets -/
namespace Tempo.Joint
open QCode Finset
variable {I : Type} {A B : I → Type} {m : I → Scale}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)] {x : I → Word}
    {S T : (i:I) → Finset (A i)} {a : (i:I) → A i}
namespace Ready

theorem asSet (h : Ready m x (fun i => (S i).serial)) : Ready m x S := h

theorem vac (m : I → Scale) (x : I → Word) (A : I → Type) [∀ i,QCode (A i)] :
    Ready m x (fun i => (∅ : Finset (A i))) :=
  asSet ((Ready.nil m x A).change fun _ => serial_empty.symm)

theorem singleton (h : Ready m x a) :
    Ready m x (fun i => ({a i} : Finset (A i))) :=
  asSet ((h.cons (Ready.nil m x A)).change fun _ => (serial_singleton _).symm)

theorem insert [∀ i,DecidableEq (A i)] (h : Ready m x a) (hs : Ready m x S) :
    Ready m x (fun i => Insert.insert (a i) (S i)) :=
  asSet ((h.put hs.serial).change fun _ => put_set ..)

theorem union [∀ i,DecidableEq (A i)] (hs : Ready m x S) (ht : Ready m x T) :
    Ready m x (fun i => S i ∪ T i) :=
  (hs.serial.append ht.serial).toSet.change fun _ => by ext;simp

theorem setMem (h : Ready m x a) (hs : Ready m x S) :
    Judge m x (fun i => a i ∈ S i) :=
  (h.mem hs.serial).iff fun _ => mem_serial

theorem inhabited (h : Ready m x S) : Judge m x (fun i => (S i).Nonempty) :=
  h.serial.isEmpty.neg.iff fun _ => by rw [serial_eq_nil,nonempty_iff_ne_empty]

theorem keep (h : Ready m x S) (p : ∀ i,A i → Prop) [∀ i,DecidablePred (p i)]
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready (m ∘ j) y a → (∀ i,a i ∈ S (j i)) → Judge (m ∘ j) y (fun i => p (j i) (a i))) :
    Ready m x (fun i => (S i).filter (p i)) :=
  asSet ((h.serial.filter p (fun r b hb hmem => body r b hb (fun i =>
    mem_serial.mp (hmem i)))).change fun _ => serial_filter ..)

theorem forAll (h : Ready m x S) (p : ∀ i,A i → Prop)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready (m ∘ j) y a → (∀ i,a i ∈ S (j i)) → Judge (m ∘ j) y (fun i => p (j i) (a i))) :
    Judge m x (fun i => ∀ a ∈ S i,p i a) := by
  classical
  apply (h.keep (fun i a => ¬p i a)
    (fun r a ha he => (body r a ha he).neg)).inhabited.neg.iff
  intro i
  simp [Finset.Nonempty]

theorem sub (hs : Ready m x S) (ht : Ready m x T) :
    Judge m x (fun i => S i ⊆ T i) := by
  have := hs.forAll (fun i a => a ∈ T i) (fun r _ ha _ => ha.setMem (ht.via r))
  exact this.iff fun _ => by simp only [Finset.subset_iff]

theorem strict (hs : Ready m x S) (ht : Ready m x T) :
    Judge m x (fun i => S i ⊂ T i) :=
  ((hs.sub ht).and (ht.sub hs).neg).iff fun _ => Finset.ssubset_def.symm

theorem diff [∀ i,DecidableEq (A i)] (hs : Ready m x S) (ht : Ready m x T) :
    Ready m x (fun i => S i \ T i) :=
  (hs.keep (fun i a => a ∉ T i) (fun r _ ha _ => (ha.setMem (ht.via r)).neg)).change
    fun _ => by ext;simp

theorem inter [∀ i,DecidableEq (A i)] (hs : Ready m x S) (ht : Ready m x T) :
    Ready m x (fun i => S i ∩ T i) :=
  (hs.keep (fun i a => a ∈ T i) (fun r _ ha _ => ha.setMem (ht.via r))).change
    fun _ => by ext;simp

theorem disjoint [∀ i,DecidableEq (A i)] (hs : Ready m x S) (ht : Ready m x T) :
    Judge m x (fun i => Disjoint (S i) (T i)) :=
  ((hs.inter ht).eq (vac m x A)).iff fun _ => Finset.disjoint_iff_inter_eq_empty.symm

theorem image [∀ i,DecidableEq (B i)] (h : Ready m x S) (f : ∀ i,A i → B i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready (m ∘ j) y a → (∀ i,a i ∈ S (j i)) → Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (S i).image (f i)) :=
  (h.serial.map f (fun r b hb he =>
    body r b hb (fun i => mem_serial.mp (he i)))).toSet.change fun _ => by ext;simp
end Ready
end Tempo.Joint


/-! Flatten -/
namespace Tempo.Joint
open QCode Finset
variable {α : Type} [QCode α]
variable {I : Type} {A B : I → Type} {m : I → Scale}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)] {x : I → Word}
    {S : (i:I) → Finset (A i)}

theorem Ready.flatten {l : (i:I) → List (List (A i))} (h : Ready m x l) :
    Ready m x (fun i => (l i).flatten) := by
  have ht : Tame m x (fun i => ([] : List (A i))) l
      (fun _ a b => a++b) :=
    (h.space.pull (Tail.i (l:=l))).mono fun t =>
      (flatten_size (m t.i) t.t).trans (room.part _ t.sub)
  exact (h.induct (Ready.nil m x A) ht (fun _ _ _ ha hb _ => ha.append hb)).change
    fun _ => flat_eq _

theorem Ready.biUnion [∀ i,DecidableEq (B i)] (h : Ready m x S)
    (f : ∀ i,A i → Finset (B i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready (m ∘ j) y a → (∀ i,a i ∈ S (j i)) → Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (S i).biUnion (f i)) := by
  have ht := h.serial.map (fun i a => (f i a).serial)
    (fun r b hb he => (body r b hb (fun i => mem_serial.mp (he i))).serial)
  apply ht.flatten.toSet.change
  intro i
  ext b
  simp
end Tempo.Joint
