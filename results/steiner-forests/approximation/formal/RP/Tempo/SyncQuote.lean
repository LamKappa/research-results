import RP.Tempo.SyncCall

/-! Market -/
namespace Tempo.Joint
open Finset QCode Rates
variable {I J : Type} {A : I → Type} [∀ i,QCode (A i)] [∀ i,DecidableEq (A i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {b : ∀ i,Pool (A i)} {a : ∀ i,A i} {S : ∀ i,Finset (A i)}
structure Priced (m : I → Scale) (x : I → Word) (b : ∀ i,Pool (A i)) : Prop where
  keys : Ready m x (fun i => (b i).keys)
  eligible : Ready m x (fun i => (b i).eligible)
  linked : ∀ ⦃J : Type⦄ ⦃j : J → I⦄ ⦃y : J → Word⦄, Refines m x y j →
    ∀ u v : ∀ t,A (j t), Ready (m ∘ j) y u → Ready (m ∘ j) y v →
      Judge (m ∘ j) y (fun t => (b (j t)).links (u t) (v t)=true)
  rate : CanCall m x (fun i => (b i).s)
  exposure : CanCall m x (fun i => (b i).y)
  ratio : CanCall m x (fun i => (b i).x)
namespace Priced
omit [(i : I) → DecidableEq (A i)] in
theorem via (h : Priced m x b) (r : Refines m x y j) : Priced (m ∘ j) y (fun i => b (j i)) :=
  ⟨h.keys.via r,h.eligible.via r,fun ⦃_ _ _⦄ u => h.linked (r.comp u),
     h.rate.via r,h.exposure.via r,h.ratio.via r⟩

theorem touched (h : Priced m x b) (ha : Ready m x a) :
    Ready m x (fun i => (b i).touched (a i)) :=
  h.keys.keep _ fun r v hv _ => (hv.ne (ha.via r)).and
    (h.linked r _ v (ha.via r) hv)

theorem cost (h : Priced m x b) (hs : Ready m x S) (ha : Ready m x a) :
    Ready m x (fun i => (b i).load (S i) (a i)) := by
  have hu := (h.touched ha).setSum
    (fun i e => (b i).outside (S i) e * (b i).y e) (by
      intro J j y r e he _
      exact ((he.setMem (hs.via r)).ite (Ready.fixed _ _ 0)
        (h.rate r e he).offer).mul (h.exposure r e he))
  exact hu.div (h.exposure.atValue ha)
omit [(i : I) → DecidableEq (A i)] in
theorem quota (h : Priced m x b) (ha : Ready m x a) :
    Ready m x (fun i => (b i).budget (a i)) :=
  let hd := h.rate.atValue ha
  hd.subRat hd.discount

theorem step (h : Priced m x b) (hs : Ready m x S) :
    Ready m x (fun i => (b i).step (S i)) :=
  hs.keep _ fun r _ ha _ =>
    ((h.via r).cost (hs.via r) ha).ratLe ((h.via r).quota ha)

theorem closed (h : Priced m x b) :
    Ready m x (fun i => (b i).active) := by
  have hc := h.eligible.space.mul
    ((Small.const _ 4).add ((Small.const _ 2).mul h.eligible.space))
  have eq (i : I) (k : ℕ) :
      (b i).step^[k] (b i).eligible=(b i).loop (b i).eligible k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Pool.loop,ih]
  refine (h.eligible.serial.repeat (w:=fun i => (b i).step) h.eligible hc ?_
    (fun r _ hs _ => (h.via r).step hs)).change ?_
  · intro i k _
    rw [eq]
    exact smaller_set _ ((b i).loop_sub ..)
  intro i
  rw [eq,length_serial];rfl

theorem amount (h : Priced m x b) (ha : Ready m x a) :
    Ready m x (fun i => (b i).chargeRate (a i)) :=
  (ha.setMem h.closed).ite (h.cost h.closed ha)
    ((ha.setMem h.eligible).ite (h.quota ha) (Ready.fixed _ _ 0))

theorem answer (h : Priced m x b) (ha : Ready m x a) :
    Ready m x (fun i => ((b i).answer (a i)).v) := by
  have hr (z : State) := (h.rate.atValue ha).reply
    (h.ratio.atValue ha) (h.amount ha) z
  refine ((ha.setMem h.closed).ite (hr .openQ)
    ((ha.setMem h.eligible).ite (hr .closed) (hr .absent))).change ?_
  intro i
  rw [Pool.answer,Pool.state]
  split
  · rfl
  split <;> rfl
end Priced
end Tempo.Joint

/-! Reply -/
namespace Tempo.Joint
open Finset R85
variable {I A : Type} {B : I → Type} {m : I → Scale} {x : I → Word}

theorem Ready.fixedAverage (l : List A) (f : I → A → ℚ)
    (h : ∀ a,Ready m x (fun i => f i a)) :
    Ready m x (fun i => R85.average l (f i)) := by
  apply ((Ready.fixedMap l f h).sum.div (Ready.fixed _ _ (l.length:ℚ))).change
  intro i
  rw [R85.average,Net.sum_get]

theorem Ready.pageMean {l : ∀ i,List (B i)}
    (h : Ready m x (fun i => List.finRange (l i).length)) (f : ∀ i,B i → ℚ)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ t,Fin (l (j t)).length,Ready (m ∘ j) y a →
      Ready (m ∘ j) y (fun i => f (j i) ((l (j i)).get (a i)))) :
    Ready m x (fun i => R85.average (l i) (f i)) := by
  have ht : Ready m x (fun i => (univ:Finset (Fin (l i).length))) :=
    h.toSet.change fun _ => by ext;simp
  exact (ht.setSum _ fun r a ha _ => body r a ha).div
    (h.length.coe.change fun _ => by rw [List.length_finRange])
end Tempo.Joint
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Parcel
namespace Public
variable {s : ∀ i,Prices (D i)} {b : ∀ i,ListOf (D i)} {u : ∀ i,Mask (D i)}
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem namesAvailable [∀ i,Nonempty (D i)] (hg : Given m x g) :
    Ready m x (fun i => Parcel.first (D i)) :=
  hg.names.serial.head fun _ => fun he => Finset.univ_nonempty.ne_empty (serial_eq_nil.mp he)

theorem offered (hh : Public m x g P h) (hb : MenuWord m x b) (hs : CanCall m x s) :
    Priced m x (fun i => viewed (g i) (P i) (h i) (s i) (b i)) := by
  refine ⟨hh.labels,hb.openRows,?_,hs,?_,?_⟩
  · intro J j y r a v ha hv
    have ht := (hb.packet r a ha).contents
    have hc := ht.anyOf (fun i d => v i d ≠ 0)
      fun ⦃_ _ _⦄ q _ hd _ => ((hh.graph.names.via (r.comp q)).readTable (hv.via q) hd).ne (Ready.fixed _ _ 0)
    exact hc.iff fun i => decide_eq_true_iff.symm
  · intro J j y r a ha
    exact (hh.via r).exposure ha
  intro J j y r a ha
  exact (hh.via r).fraction ha

theorem price (hh : Public m x g P h) (hb : MenuWord m x b) (hs : CanCall m x s)
    (hu : Ready m x u) :
    Ready m x (fun i => rate (g i) (P i) (h i) (s i) (b i) (u i)) :=
  (hh.offered hb hs).answer hu

theorem per_level (hh : Public m x g P h) (hs : CanCall m x s)
    (hu : Ready m x u) (hd : Ready m x d) (j : ℕ) :
    Ready m x (fun i => average (sheets (g i) (P i) (h i) (R85.Sweep.indexAt j))
     fun z => rate (g i) (P i) (h i) (s i) (realList (g i) (P i) (h i) j (d i) z) (u i)) := by
  have ht := hh.menus (R85.Sweep.indexAt j)
  apply ht.enum.pageMean
  intro K k w q a ha
  have hz := ht.point q a ha
  have hv := hh.via q
  exact hv.price (hv.actual hz (hd.via q) j) (hs.via q) (hu.via q)

theorem direction (hh : Public m x g P h) (hs : CanCall m x s)
    (hd : Ready m x d) :
    CanCall m x (fun i => Parcel.direction (g i) (P i) (h i) (d i) (s i)) := by
  intro J j y r a ha
  simp only [Parcel.direction,Parcel.across]
  apply Ready.fixedAverage (List.range R85.Sweep.visits)
  intro n
  exact (hh.via r).per_level (hs.via r) ha (hd.via r) n
end Public
end Tempo.Joint

/-! Alphabet -/
namespace Tempo.Joint
open Finset QCode R85 Parcel
variable {I J : Type} {A B D : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,QCode (D i)] [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    {m : I → Scale} {x : I → Word} {S : ∀ i,Finset (A i)} {l : ∀ i,List (Mask (D i))}
    {z w : ∀ i,Mask (D i)} {v : ∀ i,Finset (Mask (D i))}

theorem Ready.picks [∀ i,DecidableEq (A i)] (h : Ready m x S) (k : ℕ) :
    Ready m x (fun i => Parcel.picks (S i) k) := by
  induction k with
  | zero => exact (Ready.vac m x A).singleton
  | succ k ih =>
    simp only [Parcel.picks]
    exact (Ready.vac m x A).insert (h.biUnion _ fun r _ ha _ =>
      (ih.via r).image _ (fun t _ hb _ => (ha.via t).insert hb))

theorem Ready.bounded [∀ i,DecidableEq (A i)] (h : Ready m x S) (k : ℕ) :
    Ready m x (fun i => Parcel.bounded (S i) k) :=
  (h.picks k).change fun _ => by ext;rw [bounded_iff,in_picks]

theorem Ready.plusBit {a b : I → Bit} (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => a i+b i) :=
  (ha.xor hb).change fun i => by
    rw [sub_eq_add_neg]
    have he : -(b i)=b i := by rcases bit_cases (b i) with h|h <;> rw [h] <;> decide
    rw [he]
omit [∀ i,DecidableEq (D i)] in
theorem Ready.zeroVec (hu : Ready m x (fun i => (univ:Finset (D i)))) :
    Ready m x (fun i => (0:Mask (D i))) :=
  hu.table (CanCall.fixed m x D (0:Bit))

theorem Ready.plusVec (hu : Ready m x (fun i => (univ:Finset (D i))))
    (hz : Ready m x z) (hw : Ready m x w) : Ready m x (fun i => z i+w i) :=
  hu.table fun ⦃_ _ _⦄ r _ ha =>
    ((hu.via r).readTable (hz.via r) ha).plusBit ((hu.via r).readTable (hw.via r) ha)

theorem Ready.sumVec (hu : Ready m x (fun i => (univ:Finset (D i)))) (hl : Ready m x l) :
    Ready m x (fun i => (l i).sum) := by
  have hz : Ready m x (fun _ => (univ : Finset Bit)) := Ready.fixed ..
  have hp := Capped.table hu (Capped.uni hz)
  have ht : Tame m x (fun i => (0:Mask (D i))) l (fun _ a b => a+b) :=
    hp.tame fun _ _ _ _ => trivial
  apply (hl.induct hu.zeroVec ht (fun r _ _ ha hb _ =>
    (hu.via r).plusVec ha hb)).change
  intro i
  induction l i <;> simp [*]

theorem Ready.alphabet (hu : Ready m x (fun i => (univ : Finset (D i))))
    (hv : Ready m x v) (k : ℕ) (hs : ∀ i,(v i).card ≤ k) :
    Ready m x (fun i => Parcel.alphabet (v i)) := by
  have ht := hv.members.picks k
  have hl := ht.image (fun i (a : Finset (↥(v i))) => ∑ b ∈ a,b.val) (by
    intro J j y r a ha _
    have he := ha.serial.map (fun _ => Subtype.val) fun _ _ hb _ => hb.coerce
    exact ((hu.via r).sumVec he).change fun _ => serial_sum ..
    )
  exact hl.change fun i => with_bits _ (hs i)
end Tempo.Joint

/-! Register -/
namespace Tempo.Joint
open QCode Finset R85 Parcel
variable {I : Type} {D : I → Type} [∀ i,QCode (D i)]
    [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    {m : I → Scale} {x : I → Word} {A : ∀ i, Finset (D i)}
    {S H : ∀ i, Finset (Mask (D i))}

theorem Ready.screen (hu : Ready m x (fun i => (univ:Finset (D i))))
    (ha : Ready m x A) (hs : Ready m x S) (k : ℕ) (hk : ∀ i,(S i).card ≤ k) :
    Judge m x (fun i => Parcel.screen (A i) (S i)) := by
  apply (hu.alphabet hs k hk).forAll
  intro J j y r v hv _
  have hz := (ha.via r).forAll (fun i d => v i d = 0) fun t _ hd _ =>
    ((hu.via (r.comp t)).readTable (hv.via t) hd).eq (Ready.fixed _ _ 0)
  exact hz.imp (hv.eq ((hu.via r).zeroVec))

theorem Ready.bases (hu : Ready m x (fun i => (univ:Finset (D i))))
    (hh : Ready m x H) (k : ℕ) :
    Ready m x (fun i => baseList (H i) k) := by
  let L := fun i => Parcel.bounded (univ:Finset (D i)) k ×ˢ Parcel.bounded (H i) k
  have hl : Ready m x L := (hu.bounded k).productSet (hh.bounded k)
  have h₀ := hl.keep (fun _ a => Parcel.screen a.1 a.2)
    fun r _ ht hm => (hu.via r).screen ht.proj1 ht.proj2 k
      (fun i => (bounded_iff.mp (mem_product.mp (hm i)).2).2)
  apply h₀.image
  intro J j y r t ht hm
  have hk : ∀ i,(t i).2.card ≤ k := fun i =>
    (bounded_iff.mp (mem_product.mp (mem_filter.mp (hm i)).1).2).2
  have he := (hu.via r).alphabet ht.proj2 k hk
  exact ht.proj1.zip ((hh.via r).keep _ (fun s _ hz _ => hz.setMem (he.via s)))

theorem Ready.clear (hu : Ready m x (fun i => (univ:Finset (D i))))
    (ha : Ready m x A) (hs : Ready m x S) :
    Ready m x (fun i => clearBase (A i) (S i)) :=
  hs.keep _ fun r _ hz _ => (ha.via r).forAll _ fun t _ hd _ =>
    ((hu.via (r.comp t)).readTable (hz.via t) hd).eq (Ready.fixed _ _ 0)
end Tempo.Joint
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Parcel

theorem Public.entries (hh : Public m x g P h) (M : Setup) :
    Ready m x (fun i => Parcel.entries (g i) (P i) (h i) M) := by
  apply (hh.graph.names.bases hh.labels (M.b*M.n)).image
  intro J j y r v hv _
  exact hv.proj1.zip (hv.proj2.keep _ fun t _ ha _ =>
    ((hh.via (r.comp t)).rights periods ha).sub (hv.proj2.via t))
end Tempo.Joint

/-! Universe -/
namespace Tempo.Joint
open QCode Finset
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : I → Scale} {x : I → Word} {a : ∀ i,A i} {b : ∀ i,B i}
namespace Ready

theorem left (B : I → Type) [∀ i,QCode (B i)] (h : Ready m x a) :
    Ready m x (fun i => (Sum.inl (a i):A i ⊕ B i)) :=
  (Fast.fixed m x [0]).cat h.use

theorem right (A : I → Type) [∀ i,QCode (A i)] (h : Ready m x b) :
    Ready m x (fun i => (Sum.inr (b i):A i ⊕ B i)) :=
  (Fast.fixed m x [1]).cat h.use

theorem bySum {C : I → Type} [∀ i,QCode (C i)] {v : ∀ i,C i} {s : ∀ i,A i ⊕ B i}
    (hs : Ready m x s)
    (left : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ i,A (j i),Ready (m ∘ j) y a → (∀ i,s (j i)=Sum.inl (a i)) →
      Ready (m ∘ j) y (fun i => v (j i)))
    (right : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ b : ∀ i,B (j i),Ready (m ∘ j) y b → (∀ i,s (j i)=Sum.inr (b i)) →
      Ready (m ∘ j) y (fun i => v (j i))) :
    Ready m x v := by
  have ht : Fast m x (fun i => [(word (s i)).headD 0]) := by
    apply hs.use.thenDo
    apply Fast.atom .head (fun _ => trivial)
    · intro i;rfl
    apply Small.mono (Small.refl _)
    intro i
    simp only [Scale.more,Scale.empty,Nat.add_zero]
    cases s i <;> exact Nat.le_add_right ..
  have h₀ : Judge m x (fun i => (s i).isLeft=true) :=
    (ht.lex (Fast.fixed m x [0])).iff fun i => by
      cases s i with
      | inl a => exact iff_of_true le_rfl rfl
      | inr b =>
        have h' : ([0]:Word)<[1] := List.Lex.rel (by norm_num)
        exact iff_of_false (not_le.mpr h') (by simp)
  apply h₀.cases
  · let p := fun i => (s i).isLeft=true
    have h' (t : Subtype p) : ∃ a, s t.val=Sum.inl a := by
      have := t.property
      cases he : s t.val <;> simp_all [p]
    choose a he using h'
    have r : Refines m x (fun i : Subtype p => x i) Subtype.val := Fast.self ..
    exact left r a ((hs.via r).use.trim.change fun i => by rw [he];rfl) he
  · let p := fun i => ¬(s i).isLeft=true
    have h' (t : Subtype p) : ∃ b, s t.val=Sum.inr b := by
      have := t.property
      cases he : s t.val <;> simp_all [p]
    choose b he using h'
    have r : Refines m x (fun i : Subtype p => x i) Subtype.val := Fast.self ..
    exact right r b ((hs.via r).use.trim.change fun i => by rw [he];rfl) he
variable [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]
    [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]

theorem option (h : Ready m x (fun i => (univ : Finset (A i)))) :
    Ready m x (fun i => (univ : Finset (Option (A i)))) :=
  ((Ready.none _ _ A).insert (h.image (fun _ => Option.some)
    fun _ _ ha _ => ha.some)).change fun _ => by ext z;cases z <;> simp

theorem universeSum (h : Ready m x (fun i => (univ:Finset (A i))))
    (g : Ready m x (fun i => (univ:Finset (B i)))) :
    Ready m x (fun i => (univ:Finset (A i ⊕ B i))) := by
  have hl := h.image (fun i => Sum.inl (β:=B i)) fun _ _ ha _ => ha.left _
  have hr := g.image (fun i => Sum.inr (α:=A i)) fun _ _ hb _ => hb.right _
  exact (hl.union hr).change fun _ => by ext a;cases a <;> simp

theorem universeProd (h : Ready m x (fun i => (univ:Finset (A i))))
    (g : Ready m x (fun i => (univ:Finset (B i)))) :
    Ready m x (fun i => (univ:Finset (A i × B i))) :=
  (h.productSet g).change fun _ => by ext;simp
omit [∀ i,Fintype (B i)] [∀ i,DecidableEq (B i)] in
theorem writeFunc (h : Ready m x (fun i => (univ:Finset (A i))))
    {f : ∀ i,A i → B i} (hf : Ready m x f) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Function.update (f i) (a i) (b i)) := by
  apply h.table
  intro J j y r c hc
  exact ((hc.eq (ha.via r)).ite (hb.via r) ((h.via r).readTable (hf.via r) hc)).change
    fun _ => by simp only [Function.update_apply]

theorem maps {T : Type} [Fintype T] [DecidableEq T] [QCode T]
    (h : Ready m x (fun i => (univ:Finset (B i)))) (hb : Ready m x b) :
    Ready m x (fun i => (univ : Finset (T → B i))) := by
  have ht (l : List T) : Ready m x (fun i => ranges (b i) l) := by
    induction l with
    | nil =>
      have hu : Ready m x (fun i => fun _ : T => b i) :=
        (Ready.fixed m x (univ:Finset T)).table fun ⦃_ _ _⦄ r _ _ => hb.via r
      exact hu.singleton
    | cons a l ih =>
      simp only [ranges]
      exact ih.biUnion _ fun r _ hf _ =>
        (h.via r).image _ fun s _ hv _ =>
          (Ready.fixed _ _ (univ:Finset T)).writeFunc (hf.via s) (Ready.fixed _ _ a) hv
  exact (ht univ.serial).change fun _ => enumerated _
end Ready
end Tempo.Joint

/-! Device -/
namespace Tempo.Joint
open R85 R85.Parcel R85.Parcel.Dispatch Finset QCode
variable {I J : Type} {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {V T G : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (T i)] [∀ i,QCode (G i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (T i)] [∀ i,DecidableEq (G i)]
    {z : ∀ i, Device (V i) (T i) (G i)}
    {k : ℕ} {w : ∀ i, Memory (G i) k}
    {u v : ∀ i,V i} {a : ∀ i,G i}
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.assign {A : Type} [QCode A] [Fintype A] (f : ∀ i,A → T i)
    (h : ∀ b, Ready m x (fun i => f i b)) : Ready m x f :=
  Ready.fixedMap (univ : Finset A).serial f h
structure Circuit (m : I → Scale) (x : I → Word) (z : ∀ i,Device (V i) (T i) (G i)) : Prop where
  src : CanCall m x (fun i => (z i).src)
  dst : CanCall m x (fun i => (z i).dst)
  keys : CanCall m x (fun i a => ((z i).info a).keys)
  value : CanCall m x (fun i a => ((z i).info a).price)
namespace Circuit
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (T i)] [(i : I) → DecidableEq (G i)] in
theorem via (h : Circuit m x z) (r : Refines m x y j) : Circuit (m ∘ j) y (fun i => z (j i)) :=
  ⟨h.src.via r,h.dst.via r,h.keys.via r,h.value.via r⟩
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (T i)] [(i : I) → DecidableEq (G i)] in
theorem fee (h : Circuit m x z) :
    CanCall m x (fun i => (z i).fee) := by
  intro J j y r l hl
  have hz := hl.map (fun i a => ((z (j i)).info a).price) (fun q b hb _ => h.value (r.comp q) b hb)
  exact hz.sum.change fun _ => by simp [Device.fee,Parcel.price,Function.comp_def]
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (T i)] in
omit [(i : I) → DecidableEq (G i)] in
theorem shift (h : Circuit m x z) (hw : Ready m x w) (ha : Ready m x a) :
    Ready m x (fun i => Parcel.shift (z i).info (a i) (w i)) := by
  apply (h.keys.atValue ha).inhabited.ite _ hw
  apply Ready.assign
  intro v
  by_cases hv : v.val=0
  · exact ha.some.change fun _ => (ite_eq_left hv).symm
  let l : Fin k := ⟨v.val-1,by omega⟩
  exact ((Ready.fixed m x (univ:Finset (Fin k))).readTable hw (Ready.fixed _ _ l)).change
    fun _ => (ite_eq_right hv).symm
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (G i)] in
theorem permits [∀ i,Fintype (G i)] (h : Circuit m x z)
    (hu : Ready m x (fun i => (univ:Finset (G i))))
    (hw : Ready m x w) (ha : Ready m x a) :
    Judge m x (fun i => Accept (z i).info (w i) (a i)) := by
  apply Judge.allFixed
  intro b
  have hh := (Ready.fixed m x (univ:Finset (Fin k))).readTable hw (Ready.fixed _ _ b)
  have ht := hu.forAll
    (fun i e => w i b=some e → Disjoint ((z i).info e).keys ((z i).info (a i)).keys)
    (fun r e he _ => ((hh.via r).eq he.some).imp ((h.keys r e he).disjoint
      ((h.keys.atValue ha).via r)))
  exact ht.iff fun _ => by simp
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (T i)] [(i : I) → DecidableEq (G i)] in
theorem cheapest (h : Circuit m x z) {U : ∀ i,Finset (List (G i))} (hu : Ready m x U) :
    Ready m x (fun i => Dispatch.least (z i) (U i)) := by
  apply hu.serial.isEmpty.cases
  · apply (Ready.vac _ _ _).change
    intro i;rw [Dispatch.least,i.property]
  let p := fun i => (U i).serial≠[]
  have ht := hu.serial.restrict p
  have hv := ht.head (fun i => i.property)
  have hr := h.fee.via (j:=Subtype.val) (y:=fun i : Subtype p => x i) (Fast.self ..)
  apply (ht.tail.cheapest hr hv).singleton.change
  intro i
  have he : (U i.val).serial ≠ [] := i.property
  conv_rhs => rw [Dispatch.least,← List.cons_head_tail he]
end Circuit
end Tempo.Joint

/-! Window -/
namespace Tempo.Joint
open R85 R85.Parcel R85.Parcel.Dispatch Finset QCode
variable {I J : Type} {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {V T G : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (T i)] [∀ i,QCode (G i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (T i)] [∀ i,DecidableEq (G i)]
    {z : ∀ i, Device (V i) (T i) (G i)}
    {k : ℕ} {w : ∀ i, Memory (G i) k}
    {u v : ∀ i,V i} {a : ∀ i,G i}
variable [∀ i,Fintype (G i)] [∀ i,Fintype (V i)]
    {R : ∀ i, Registry (V i) (G i) k}

theorem ports (m : I → Scale) (x : I → Word) (k : ℕ)
    (hg : Ready m x (fun i => (univ:Finset (G i)))) :
    Ready m x (fun i => (univ:Finset (Memory (G i) k))) :=
  hg.option.maps (Ready.none ..)

theorem idleTable (m : I → Scale) (x : I → Word)
    (hv : Ready m x (fun i => (univ:Finset (V i))))
    (hg : Ready m x (fun i => (univ:Finset (G i)))) (k : ℕ) :
    Ready m x (fun i (u v : V i) (_ : Memory (G i) k) => idle (Γ:=G i) u v) := by
  apply hv.square hv
  intro J j y r a b ha hb
  have he := (ha.eq hb).ite (Ready.nil _ y (fun i => G (j i))).singleton
    (Ready.vac _ y (fun i => List (G (j i))))
  exact ((ports m x k hg).via r).table fun ⦃_ _ _⦄ s _ _ => he.via s
namespace Circuit

theorem expand (h : Circuit m x z)
    (hv : Ready m x (fun i => (univ:Finset (V i))))
    (hg : Ready m x (fun i => (univ:Finset (G i))))
    (hr : Ready m x R) (ha : Ready m x u) (hb : Ready m x v) (hw : Ready m x w) :
    Ready m x (fun i => Dispatch.expand (z i) (w i) (u i) (v i) (R i)) := by
  have hinit := (ha.eq hb).ite (Ready.nil m x G).singleton
    (Ready.vac m x (fun i => List (G i)))
  apply hinit.union
  apply hg.biUnion
  intro J j y r b h₁ _
  have hs := hv.via r
  have he := (h.via r).permits (hg.via r) (hw.via r) h₁
  have hy := (h.via r).shift (hw.via r) h₁
  have h₂ := (hr.via r).cell hs hs (h.dst r b h₁) (hb.via r)
  have hd := (ports _ _ k (hg.via r)).readTable h₂ hy
  exact (((h.src r b h₁).eq (ha.via r)).and he).ite
    (hd.image _ fun s _ ht _ => (h₁.via s).cons ht) (Ready.vac ..)

theorem step (h : Circuit m x z)
    (hv : Ready m x (fun i => (univ:Finset (V i))))
    (hg : Ready m x (fun i => (univ:Finset (G i))))
    (hr : Ready m x R) : Ready m x (fun i => Tempo.Circuit.next (z i) (R i)) := by
  apply hv.square hv
  intro J j y r a b ha hb
  apply (ports (m ∘ j) y k (hg.via r)).table
  intro K p q r' w hw
  have hs := h.via (r.comp r')
  exact hs.cheapest (hs.expand (hv.via (r.comp r')) (hg.via (r.comp r'))
    (hr.via (r.comp r')) (ha.via r') (hb.via r') hw)

theorem windows (h : Circuit m x z)
    (hv : Ready m x (fun i => (univ:Finset (V i))))
    (hg : Ready m x (fun i => (univ:Finset (G i))))
    (k : ℕ) {L : I → List ℕ} (hlt : Ready m x L) :
    Ready m x (fun i => table (z i) k (L i).length) := by
  have hpaths := ((Capped.uni hg).list hlt.lengthBound).sets (Small.const _ 1)
  have cap := Capped.table hv (Capped.table hv (Capped.table (ports _ _ k hg) hpaths))
  refine (cap.iterations (f:=fun i => Tempo.Circuit.next (z i)) hlt (idleTable _ _ hv hg k) ?_ ?_).change
    (fun _ => Tempo.Circuit.layers_eq ..)
  · intro i t ht a b w
    rw [Tempo.Circuit.layers_eq]
    exact ⟨table_one ..,fun _ he => ⟨(table_sound he).2.2.trans ht,fun _ _ => trivial⟩⟩
  exact fun r _ hr _ => (h.via r).step (hv.via r) (hg.via r) hr

theorem path (h : Circuit m x z)
    (hv : Ready m x (fun i => (univ:Finset (V i))))
    (hg : Ready m x (fun i => (univ:Finset (G i))))
    (k : ℕ) {L : I → List ℕ} (hlt : Ready m x L) (ha : Ready m x u) (hb : Ready m x v) :
    Ready m x (fun i => result (z i) k (L i).length (u i) (v i)) := by
  have ht := (h.windows hv hg k hlt).cell hv hv ha hb
  have he : Ready m x (fun i (_ : Fin k) => (none : Option (G i))) :=
    Ready.assign _ fun _ => Ready.none ..
  exact ((ports _ _ k hg).readTable ht he).serial.headOpt.fromOption (Ready.nil ..)
end Circuit
end Tempo.Joint
