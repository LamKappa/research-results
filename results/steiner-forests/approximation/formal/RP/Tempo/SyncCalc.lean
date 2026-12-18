import RP.Tempo.SyncMap


/-! Arithmetic -/
namespace Tempo.Joint
open QCode
variable {I : Type} {m : I → Scale} {x : I → Word}
  {a b : I → ℚ} {p q : I → ℕ}
namespace Ready

theorem fixed {α : Type} [QCode α] (m : I → Scale) (x : I → Word) (a : α) :
    Ready m x (fun _ => a) := Fast.fixed _ _ (word a)

theorem calc2 (h : Ready m x a) (g : Ready m x b)
    (op : Op) (ok : ∀ a b : ℚ,Eligible op (pair [a] [b])) (f : ℚ → ℚ → ℚ)
    (he : ∀ u v,op.effect (pair [u] [v])=[f u v])
    (hb : ∀ r u v,digits r (f u v) ≤ digits r u+digits r v+2) :
    Ready m x (fun i => f (a i) (b i)) := by
  apply (h.use.both g.use).thenDo
  apply Fast.atom op (fun _ => ok _ _) (fun _ => he ..)
  let sz := fun i => (m i).size (pair (word (a i)) (word (b i)))
  have h1 (i : I) : digits (m i) (a i) ≤ sz i := (space_lower ..).trans ((m i).left ..)
  have h2 (i : I) : digits (m i) (b i) ≤ sz i := (space_lower ..).trans ((m i).right ..)
  have base := ((Small.refl sz).add (Small.refl sz)).add (Small.const _ 2)
  refine ((Small.const _ 4).add ((Small.const _ 2).mul base)).mono ?_
  intro i
  exact (space_upper ..).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ ((hb (m i) _ _).trans (Nat.add_le_add_right (Nat.add_le_add (h1 i) (h2 i)) _))) _)

theorem add (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => a i + b i) :=
  h.calc2 g .add (fun _ _ => tagged ..) (· + ·) (by intros;simp [Op.effect]) sum_digits

theorem mul (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => a i * b i) :=
  h.calc2 g .mul (fun _ _ => tagged ..) (· * ·) (by intros;simp [Op.effect]) prod_digits

theorem subRat (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => a i - b i) := by
  refine h.calc2 g .sub (fun _ _ => tagged ..) (· - ·) (by intros;simp [Op.effect]) ?_
  intro r u v
  rw [sub_eq_add_neg]
  have he := sum_digits r u (-v)
  cases r <;> simpa only [digits,neg_width] using he

theorem div (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => a i / b i) := by
  refine h.calc2 g .div (fun _ _ => tagged ..) (· / ·) (by intros;simp [Op.effect]) ?_
  intro r u v
  rw [div_eq_mul_inv]
  cases r
  · simp [digits]
  simp only [digits]
  have he := mul_width u v⁻¹
  have hv := inv_width v
  omega

theorem ratLe (h : Ready m x a) (g : Ready m x b) :
    Judge m x (fun i => a i ≤ b i) :=
  (h.use.lex g.use).iff (fun i => by
    have hc : word (b i) < word (a i) ↔ b i < a i :=
      List.lex_singleton_iff (r:=(· < ·)) _ _
    rw [← not_lt,hc,not_lt])

theorem ratMax (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => max (a i) (b i)) :=
  ((h.ratLe g).ite g h).change fun _ => (max_def ..).symm

theorem coe (h : Ready m x p) : Ready m x (fun i => (p i : ℚ)) := h

theorem ofNat (h : Ready m x (fun i => (p i : ℚ))) : Ready m x p := h

theorem addNat (h : Ready m x p) (g : Ready m x q) :
    Ready m x (fun i => p i+q i) :=
  ofNat ((h.coe.add g.coe).change (fun _ => (Nat.cast_add ..).symm))

theorem mulNat (h : Ready m x p) (g : Ready m x q) :
    Ready m x (fun i => p i*q i) :=
  ofNat ((h.coe.mul g.coe).change (fun _ => (Nat.cast_mul ..).symm))

theorem natLe (h : Ready m x p) (g : Ready m x q) :
    Judge m x (fun i => p i ≤ q i) :=
  (h.coe.ratLe g.coe).iff (fun _ => Nat.cast_le)
end Ready
end Tempo.Joint


/-! Aggregate -/
namespace Tempo.Joint
open QCode Finset
variable {I : Type} {A : I → Type} {m : I → Scale}
    [∀ i,QCode (A i)] {x : I → Word} {L : I → List ℚ}
    {S : (i:I) → Finset (A i)}

theorem Ready.tameRat (h : Ready m x L) (c : ℚ) (f : ℚ → ℚ → ℚ)
    (hf : ∀ r a b,digits r (f a b) ≤ digits r a + digits r b + 2) :
    Tame m x (fun _ => c) L (fun _ => f) := by
  have ht := (Small.const _ (digits .cells c + digits .limbs c)).add ((Small.const _ 3).mul h.space)
  have hc := (Small.const _ 4).add ((Small.const _ 2).mul ht)
  apply Small.mono (hc.pull (Tail.i (l:=L)))
  intro t
  have he := digits_fold (m t.i) c f (hf _) t.t
  have hv : digits (m t.i) c ≤ digits .cells c + digits .limbs c := by cases m t.i <;> omega
  have hb := room.part (m t.i) t.sub
  exact (space_upper (m t.i) (t.t.foldr f c)).trans (by omega)

theorem Ready.sum (h : Ready m x L) : Ready m x (fun i => (L i).sum) := by
  have hs := h.induct (Ready.fixed _ _ (0:ℚ)) (h.tameRat 0 (· + ·) sum_digits)
    (fun _ _ _ ha hb _ => ha.add hb)
  apply hs.change
  intro i
  induction L i <;> simp [*]

theorem Ready.product (h : Ready m x L) : Ready m x (fun i => (L i).prod) := by
  have hs := h.induct (Ready.fixed _ _ (1:ℚ)) (h.tameRat 1 (· * ·) prod_digits)
    (fun _ _ _ ha hb _ => ha.mul hb)
  apply hs.change
  intro i
  induction L i <;> simp [*]

theorem Ready.setSum (h : Ready m x S) (f : ∀ i,A i → ℚ)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready (m ∘ j) y a → (∀ i,a i ∈ S (j i)) → Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Ready m x (fun i => ∑ a ∈ S i, f i a) := by
  classical
  exact (h.serial.map f (fun r a ha hm =>
    body r a ha (fun i => mem_serial.mp (hm i)))).sum.change
      fun _ => serial_sum .. 

theorem Ready.setProd (h : Ready m x S) (f : ∀ i,A i → ℚ)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready (m ∘ j) y a → (∀ i,a i ∈ S (j i)) → Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Ready m x (fun i => ∏ a ∈ S i, f i a) := by
  classical
  apply (h.serial.map f (fun r a ha hm =>
    body r a ha (fun i => mem_serial.mp (hm i)))).product.change
  intro i
  rw [← List.prod_toFinset _ (nodup_serial _),serial_toFinset]

theorem Ready.length {l : (i:I) → List (A i)} (h : Ready m x l) :
    Ready m x (fun i => (l i).length) := by
  apply Ready.ofNat
  have hr := (h.map (fun _ _ => (1:ℚ)) fun _ _ _ _ => fixed ..).sum
  apply hr.change
  intro i
  induction l i with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]

theorem Ready.card (h : Ready m x S) :
    Ready m x (fun i => (S i).card) :=
  h.serial.length.change fun _ => length_serial ..
end Tempo.Joint


/-! Options -/
namespace Tempo.Joint
open QCode Finset
variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : I → Scale} {x y z : I → Word}
    {a : ∀ i,A i} {b : ∀ i,B i} {l : ∀ i,List (A i)}

theorem Fast.cat (h : Fast m x y) (g : Fast m x z) :
    Fast m x (fun i => y i++z i) := by
  apply (h.both g).thenDo
  apply Fast.atom .cat (fun _ => tagged ..)
  · intro i;simp only [Op.effect,first_pair,rest_pair]
  apply Small.mono (Small.refl _)
  intro i
  simp only [Scale.append,Scale.pairing]
  omega

theorem Fast.trim (h : Fast m x y) : Fast m x (fun i => (y i).tail) := by
  apply h.thenDo
  apply Fast.atom .tail (fun _ => trivial) (fun _ => rfl)
  apply Small.mono (Small.refl _)
  intro i
  dsimp
  cases y i <;> simp [Op.effect]

theorem Fast.dropTag (h : Fast m x y) (ok : ∀ i,Delimited (y i)) : Fast m x (fun i => rest (y i)) := by
  apply h.thenDo
  apply Fast.atom .nextField ok (fun _ => rfl)
  apply Small.mono (Small.refl _)
  intro i
  have hl := congrArg (m i).size (List.take_append_drop ((y i).headD 0).num.natAbs (y i).tail)
  rw [Scale.append] at hl
  have hw : (m i).size (y i).tail ≤ (m i).size (y i) := by cases y i <;> simp
  change (m i).size (rest (y i)) ≤ _
  unfold rest
  omega
namespace Ready

theorem convert (h : Ready m x a) (he : ∀ i,word (a i)=word (b i)) :
    Ready m x b := h.use.change he

theorem restrict (h : Ready m x a) (p : I → Prop) :
    Ready (fun t => m t.val) (fun i : Subtype p => x i) (fun i => a i) := h.pull _

theorem some (h : Ready m x a) : Ready m x (fun i => Option.some (a i)) :=
  (Fast.fixed m x [0]).cat h.use

theorem none (m : I → Scale) (x : I → Word) (A : I → Type) [∀ i,QCode (A i)] :
    Ready m x (fun i => (Option.none : Option (A i))) := Fast.fixed _ _ []

theorem tail (h : Ready m x l) : Ready m x (fun i => (l i).tail) := by
  apply (h.use.dropTag fun _ => list_tag _).change
  intro i
  dsimp only
  cases l i with
  | nil => rfl
  | cons a t => exact rest_pair .. 

theorem singleOpt {q : ∀ i,Option (A i)} (h : Ready m x q) :
    Judge m x (fun i => (q i).isSome=true) := by
  have ht := (h.eq (Ready.none m x A)).neg
  exact ht.iff fun i => by cases q i <;> simp

theorem unbox {q : ∀ i,Option (A i)} (h : Ready m x q) (ht : ∀ i,(q i).isSome=true) :
    Ready m x (fun i => (q i).get (ht i)) := by
  apply h.use.trim.change
  intro i
  have aux {α : Type} [QCode α] (v : Option α) (h : v.isSome=true) :
      (word v).tail=word (v.get h) := by
    cases v with
    | none => simp at h
    | some _ => rfl
  exact aux (q i) (ht i)

theorem fromOption {q : ∀ i,Option (A i)} (h : Ready m x q) (g : Ready m x a) :
    Ready m x (fun i => (q i).getD (a i)) := by
  apply h.singleOpt.cases
  · apply ((h.restrict _).unbox (fun i => i.property)).change
    intro i
    have aux {α : Type} (v : Option α) (h : v.isSome=true) (w : α) :
        v.get h=v.getD w := by cases v <;> simp_all
    exact aux (q i.val) i.property _
  apply (g.restrict _).change
  intro i
  have he := i.property
  cases hq : q i.val with
  | none => rfl
  | some b => simp [hq] at he

theorem headOpt (h : Ready m x l) : Ready m x (fun i => (l i).head?) := by
  apply h.isEmpty.cases
  · exact (Ready.none _ _ _).change fun i => by simp [i.property]
  let p := fun i => l i≠[]
  let v := fun i : Subtype p => (l i.val).head i.property
  have hd : Ready (fun t => m t.val) (fun i : Subtype p => x i) v := by
    apply (h.restrict p).use.thenDo
    apply Fast.atom .firstField (fun _ => list_tag _)
    · intro i
      have he := List.cons_head_tail i.property
      change first (word (l i.val))=_
      rw [← he]
      exact first_pair ..
    apply Small.mono (Small.refl _)
    intro i
    exact room.member _ (List.head_mem i.property)
  exact hd.some.change fun i => (List.head?_eq_some_head i.property).symm
end Ready
end Tempo.Joint


/-! Index -/
namespace Tempo.Joint
open QCode
section
variable {α : Type}
variable [DecidableEq α]
end
variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : I → Scale} {x : I → Word} {l : ∀ i,List (A i)} {n : I → ℕ} {a : ∀ i,A i}
namespace Ready

theorem drop (h : Ready m x l) (hn : Ready m x n) :
    Ready m x (fun i => (l i).drop (n i)) := by
  have hb := Tame.sub h (fun i => retainTail (l i).length (n i))
    (by intro i t;rw [tail_eq,List.length_drop];omega)
    (by intro i t;rw [tail_eq];exact (List.drop_suffix _ _).subset)
  refine (h.induct (nil _ _ _) hb ?_).change ?_
  · intro J j y r p t hp ht _
    have he := ((h.length.via r).natLe ((hn.via r).addNat ht.length)).neg.iff
      (fun _ => not_le)
    exact he.ite (hp.cons ht) ht
  intro i
  rw [tail_eq]
  by_cases ht : n i ≤ (l i).length
  · rw [Nat.sub_sub_self ht]
  rw [List.drop_eq_nil_of_le (le_of_not_ge ht),List.drop_eq_nil_of_le (by omega)]

theorem getOpt (h : Ready m x l) (hn : Ready m x n) :
    Ready m x (fun i => (l i)[n i]?) :=
  (h.drop hn).headOpt.change fun _ => List.head?_drop

theorem unwrap {w : ∀ i,Option (A i)} (h : Ready m x w)
    (hv : ∀ i,w i=Option.some (a i)) :
    Ready m x a := by
  apply h.use.trim.change
  intro i
  rw [hv]
  rfl

theorem value {q : ∀ i,Fin (n i)} (h : Ready m x q) : Ready m x (fun i => (q i).val) := h

theorem fin {q : ∀ i,Fin (n i)} (h : Ready m x (fun i => (q i).val)) : Ready m x q := h

theorem get (h : Ready m x l) {u : ∀ i,Fin (l i).length} (hu : Ready m x u) :
    Ready m x (fun i => (l i).get (u i)) :=
  (h.getOpt hu.value).unwrap fun i => List.getElem?_eq_getElem (u i).isLt

theorem index [∀ i, DecidableEq (A i)] (h : Ready m x l) (ha : Ready m x a) :
    Ready m x (fun i => (l i).idxOf (a i)) := by
  have hb : Tame m x (fun _ => 0) l (fun i => counting (a i)) := by
    apply Small.mono ((h.lengthBound.add (Small.const _ 4)).pull (Tail.i (l:=l)))
    intro t
    dsimp only
    rw [idx_eq]
    exact (natural_header _ _).trans (Nat.add_le_add_right
      (List.idxOf_le_length.trans t.sub.length_le) 4)
  exact (h.induct (fixed m x 0) hb (fun r _ _ hp ht _ =>
    (hp.eq (ha.via r)).ite (fixed _ _ 0) (ht.addNat (fixed _ _ 1)))).change
      fun _ => idx_eq ..
end Ready
end Tempo.Joint


/-! Catalogue -/
namespace Tempo.Joint
open Finset QCode Tickets
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
  {m : I → Scale} {x : I → Word} {l : ∀ i,List (A i)}

theorem Tame.selection [∀ i,DecidableEq (A i)] (h : Ready m x l)
    (f : (i:I) → A i → Finset (A i) → Finset (A i))
    (hs : ∀ i (t : List (A i)),(t.foldr (f i) ∅).serial ⊆ t) :
    Tame m x (fun _ => ∅) l f := by
  have ht := h.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul h.space))
  apply Small.mono (ht.pull (Tail.i (l:=l)))
  intro t
  let u := t.t.foldr (f t.i) ∅
  have hsub : u ⊆ t.t.toFinset := fun a ha =>
    List.mem_toFinset.mpr (hs t.i t.t (mem_serial.mpr ha))
  have he : u.serial.length ≤ (l t.i).length := by
    rw [length_serial]
    exact ((card_le_card hsub).trans t.t.toFinset_card_le).trans t.sub.length_le
  exact (room.total _ (l:=u.serial) (x:=room (m t.i) (l t.i)) (fun _ ha =>
    room.member _ (t.sub.subset (hs t.i t.t ha)))).trans (Nat.mul_le_mul_right _ he)
variable [∀ i,DecidableEq (A i)] {F : ∀ i,Fam (A i)} {C : ∀ i, Finset (A i)}
namespace Ready

theorem hull (hf : Ready m x F) : Ready m x (fun i => Tickets.hull (F i)) :=
  hf.biUnion (fun _ => id) (fun _ _ ha _ => ha)

theorem pack {L : ∀ i,List (Finset (A i))} (h : Ready m x L) :
    Ready m x (fun i => Tickets.pack (L i)) := by
  have hb := Tame.selection h (fun _ => Tempo.Ready.accept) (by
    intro i t a ha;rw [Tempo.Ready.pack_fold,mem_serial] at ha;exact in_pack ha)
  exact (h.induct (vac _ _ _) hb fun _ _ _ ha hb _ =>
    (ha.disjoint hb.hull).ite (ha.insert hb) hb).change fun _ => Tempo.Ready.pack_fold _

theorem arms (hf : Ready m x F) (hc : Ready m x C) :
    Ready m x (fun i => Tickets.arms (F i) (C i)) := by
  have hp := hf.keep (fun i s => C i ⊂ s) (fun r _ hs _ => (hc.via r).strict hs)
  exact (hp.image (fun i s => s \ C i) (fun r _ hs _ => hs.diff (hc.via r))).serial.pack

theorem book (k d h r : ℕ) (hf : Ready m x F) (hc : Ready m x C) :
    Ready m x (fun i => listAt (F i) k d h r (C i)) := by
  induction h generalizing I r with
  | zero => exact vac .. 
  | succ h ih =>
    have ha := hf.arms hc
    have hb := ha.hull.biUnion (fun i a =>
      listAt (F i) k d h (nextTol k d r) (Insert.insert a (C i)))
      fun j _ hx _ => ih _ (hf.via j) (hx.insert (hc.via j))
    simp only [listAt]
    exact (hc.setMem hf).ite (hc.zip (vac m x (fun i => A i)).singleton).singleton
      (((fixed m x (tries k d r)).natLe ha.card).ite (hc.zip ha).singleton hb)
end Ready
end Tempo.Joint
