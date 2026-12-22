import RP.SF167.TimeTapes
import RP.SF167.SyncPacket

/-! Views -/
namespace Tempo.Joint
open QCode
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {x : I → Word} {m : I → Scale} {l : ∀ i,List (A i)}
    {u : ∀ i,Option (A i)} {f : ∀ i,A i → B i}

theorem Ready.views (hl : Ready m x l) :
    Ready m x (fun i => Tempo.views (l i)) := by
  have h := Capped.tape hl
  have hz := (h.pair (h.list hl.lengthBound)).list hl.lengthBound
  have ht := hz.tame (v:=fun _ => []) (f:=fun _ => newView) (l:=l)
    (by
      intro i t he
      change (Tempo.views t).length≤_ ∧ ∀ z ∈ Tempo.views t,_
      refine ⟨(views_length t).le.trans he.length_le,?_⟩
      intro z hz
      have hs := (containsView hz).trans he
      exact ⟨hs.subset List.mem_cons_self,(Nat.le_succ _).trans hs.length_le,
        fun _ e => hs.subset (List.mem_cons_of_mem _ e)⟩)
  exact hl.induct (Ready.nil ..) ht (fun _ _ _ ha h _ =>
    (ha.zip (h.map (fun _ => Prod.fst) fun _ _ b _ => b.proj1)).cons h)

theorem Ready.someList (hu : Ready m x u) :
    Ready m x (fun i => (u i).toList) := by
  apply hu.byOption
  · exact fun _ h => (Ready.nil ..).change fun i => by rw [h];rfl
  exact fun _ _ ha h => (ha.cons (Ready.nil ..)).change fun i => by rw [h];rfl

theorem Ready.mapOpt (hu : Ready m x u) (f : ∀ i,A i → B i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : ∀ t,A (j t),Ready (m ∘ j) y a →
        (∀ i,u (j i)=Option.some (a i)) → Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (u i).map (f i)) := by
  apply hu.byOption
  · exact fun _ h => (Ready.none ..).change fun i => by rw [h];rfl
  exact fun r a ha h => (body r a ha h).some.change fun i => by rw [h];rfl

theorem Ready.concatMap (hl : Ready m x l) (f : ∀ i,A i → List (B i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : ∀ t,A (j t),Ready (m ∘ j) y a →
        (∀ i,a i ∈ l (j i)) → Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (l i).flatMap (f i)) :=
  (hl.map f body).flatten.change fun _ => (List.flatMap_def ..).symm
end Tempo.Joint

/-! WindowPick -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R67.Net Bucket
open Road
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}
namespace Given
variable (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial) (hm : Ready m x M)
include hg hf hy hu

theorem mark (hs : Ready m x bs) :
    Ready m x (fun i => marker (g i) (f i) (Y i) (U i) C (bs i)) := by
  apply Ready.headOpt
  apply hs.views.reverse.concatMap
  intro J j y r t ht _
  have a := hg.via r
  have b := hy.via r
  have c := hu.via r
  have d := hf.via r
  have hq := a.quotes d b c C ht.proj2
  have hw := a.primitive d b C ht.proj1.proj1 ht.proj1.proj2 hq
  exact ((hw.failing c).mapOpt _ (fun s _ hj _ => (ht.via s).zip hj)).someList
include hm

theorem firstAlert :
    Ready m x (fun i => alertIndex (g i) (f i) (Y i) (U i) C (M i)) := by
  apply Ready.headOpt
  apply Ready.serial
  apply hm.keys.keep
  intro J j y r k hk _
  have hz := (hm.via r).names (hy.via r) C hk
  have he := (hg.via r).mark (hf.via r) (hy.via r) (hu.via r) C (hz.lineup (hy.via r) C)
  apply he.singleOpt.iff
  intro i
  dsimp only [decks]
  rw [Desk.memo_at _ _ (mem_serial.mpr (mem_univ _)),compute_eq,marker_maps,Option.isSome_map]

theorem posted (ho : Ready m x opt) :
    Ready m x (fun i => each (g i) (f i) (Y i) (U i) C (M i) (opt i)) := by
  apply ho.byOption
  · intro J j y r he
    exact ((Ready.fixed (m ∘ j) y (0:ℚ)).zip (hg.directTable.via r)).change
      fun i => by rw [he];rfl
  intro J j y r k hk he
  have hq := (hg.via r).quotePage (hf.via r) (hy.via r) (hu.via r) C (hm.via r) hk
  exact ((((hm.via r).names (hy.via r) C hk).top (hy.via r) C).zip hq).change
    fun i => by rw [he];rfl
omit hf hy hu hm in
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem rateFor {p : ∀ i,Posted (V i)} (hp : Ready m x p) (hv : Ready m x v) :
    Ready m x (fun i => listPrice (v i) (p i)) :=
  (hp.proj2.cell hg.points hg.points hv.proj1 hv.proj2).add
    ((Ready.fixed _ _ (2:ℚ)).mul hp.proj1)

theorem favorite (hv : Ready m x v) :
    Ready m x (fun i => preferred (g i) (f i) (Y i) (U i) C (M i) (v i)) := by
  apply hm.keys.option.serial.cheapest _ (Ready.none ..)
  intro J j y r o ho
  have h := hg.via r
  exact h.rateFor (h.posted (hf.via r) (hy.via r) (hu.via r) C (hm.via r) ho) (hv.via r)

theorem booked (hv : Ready m x v) :
    Ready m x (fun i => bookRow (g i) (f i) (Y i) (U i) C (M i) (v i)) :=
  hg.posted hf hy hu C hm (hg.favorite hf hy hu C hm hv)

theorem amount :
    CanCall m x (fun i => Dispatch.amount (g i) (f i) (Y i) (U i) C (M i)) := by
  intro J j y r v hv
  have h := hg.via r
  have he := h.booked (hf.via r) (hy.via r) (hu.via r) C (hm.via r) hv
  exact (h.can h.edges hv.proj1 hv.proj2).ite (h.rateFor he hv) (Ready.fixed ..)

theorem weight :
    CanCall m x (fun i => Dispatch.weight (g i) (f i) (Y i) (U i) C (M i)) :=
  fun ⦃_ _ _⦄ r _ hv =>
    ((hg.via r).booked (hf.via r) (hy.via r) (hu.via r) C (hm.via r) hv).proj1
end Given
end Tempo.Joint

/-! Physical -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R67.Net Bucket
open Road
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}
open R67.Net.Band.Desk
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem pathEdge (hp : Ready m x P) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => rawEdge (g i) (P i) (a i) (b i)) := by
  have hu := (hg.base hp).cell hg.points hg.points ha hb
  have hf : Ready m x (fun i => fitting (g i) (P i) (a i) (b i)) :=
    hp.keep _ fun r e he _ =>
      ((hg.via r).connection he (ha.via r) (hb.via r)).and ((hg.cost r e he).eq (hu.via r))
  apply hf.serial.headOpt.byOption
  · exact fun r he => (hp.via r).change fun i => by rw [rawEdge,hg.codeE,he]
  exact fun r _ he hz => he.singleton.change fun i => by rw [rawEdge,hg.codeE,hz]
omit [(i : I) → DecidableEq (D i)] in
theorem pathList (hp : Ready m x P) {l : ∀ i,List (V i × V i)} (hl : Ready m x l) :
    Ready m x (fun i => rawList (g i) (P i) (l i)) := by
  let f := fun i (a : V i × V i) (b : Finset (E i)) => rawEdge (g i) (P i) a.1 a.2 ∪ b
  have ht := (Capped.field hg.edges).tame (l:=l) (f:=f) (v:=fun _ => ∅) (fun _ _ _ => trivial)
  apply (hl.induct (Ready.vac ..) ht (fun r _ _ ha hb _ =>
    ((hg.via r).pathEdge (hp.via r) ha.proj1 ha.proj2).union hb)).change
  intro i
  induction l i with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih];rfl
omit [(i : I) → DecidableEq (D i)] in
theorem slimPath (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Slim.path (g i) (a i) (b i)) :=
  hg.pathList hg.edges
    ((hg.routes hg.edges (hg.base hg.edges)).cell hg.points hg.points ha hb).traces
omit [(i : I) → DecidableEq (D i)] in
theorem moreEdges (hp : Ready m x P) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Slim.newEdges (g i) (P i) (a i) (b i)) :=
  ((hg.prepay hp).slimPath ha hb).diff hp
omit [(i : I) → DecidableEq (D i)] in
theorem spread (hp : Ready m x P) (hs : Ready m x S) :
    Ready m x (fun i => (g i).spread (P i) (S i)) :=
  (hs.mapSet _ fun r _ ha => (hg.via r).block (hp.via r) ha).card
omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem known (hf : CanCall m x f) (hp : Ready m x P) (hi : Ready m x i₀) :
    Judge m x (fun i => Known (g i) (f i) (P i) (i₀ i)) := by
  apply Judge.allFixed
  intro j
  have hz := hg.ask.atValue ((reserve m x).readTable (hf.atValue hi) (Ready.fixed _ _ j))
  exact hg.walk hp hz.proj1 hz.proj2
omit [(i : I) → DecidableEq (D i)] in
theorem pin (hs : Ready m x S) (hp : Ready m x P) (ha : Ready m x a) :
    Judge m x (fun i => Pinned (g i) (S i) (P i) (a i)) :=
  hs.anyOf _ fun ⦃_ _ _⦄ r _ hb _ => (hg.via r).walk (hp.via r) (ha.via r) hb
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem entry (hf : CanCall m x f) (hi : Ready m x i₀) :
    Ready m x (fun i => ((g i).ask (f i (i₀ i) center)).1) :=
  (hg.ask.atValue ((reserve m x).readTable (hf.atValue hi) (Ready.fixed _ _ center))).proj1
end Given
end Tempo.Joint

/-! Anchors -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R67.Net Bucket
open Road
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}
omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.together (ha : Ready m x (fun i => (A i).material))
    (hb : Ready m x (fun i => (A i).claims)) : Ready m x A := ha.zip hb
omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.witness (h : Ready m x A) :
    Ready m x (fun i => ((A i).material,(A i).claims)) := h
omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.material (h : Ready m x A) :
    Ready m x (fun i => (A i).material) := h.witness.proj1
omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.redeemed (h : Ready m x A) :
    Ready m x (fun i => (A i).claims) := h.witness.proj2
omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.beginHere (m : I → Scale) (x : I → Word)
    (g : ∀ i,Net (V i) (E i) (D i)) (f : ∀ i,T i → Pouch (D i))
    (S : ∀ i,Finset (V i)) :
    Ready m x (fun i => beginAt (g i) (f i) (S i)) :=
  Ready.together (Ready.vac ..) (Ready.vac ..)
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem ticketBill (hw : Ready m x A) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Dispatch.bill (A i) (a i) (b i)) :=
  (Ready.fixed m x R67.p).mul (hg.bill (hg.moreEdges hw.material ha hb))
omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem pay (hw : Ready m x A) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Dispatch.pay (A i) (a i) (b i)) :=
  Ready.together (hw.material.union (hg.moreEdges hw.material ha hb)) hw.redeemed
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem feeChange (hu : CanCall m x U) (hw : Ready m x A) :
    Ready m x (fun i => Parcel.debit (U i) (A i)) :=
  ((Ready.fixed m x R67.p).mul (hg.bill hw.material)).subRat
    (hw.redeemed.setSum _ fun r a he _ => hu r a he)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem diffFee (hu : CanCall m x U) (hw : Ready m x A) (hv : Ready m x A') :
    Ready m x (fun i => Parcel.charge (U i) (A i) (A' i)) :=
  (hg.feeChange hu hv).subRat (hg.feeChange hu hw)
omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem diffRoots (hs : Ready m x S) (hw : Ready m x A) (hv : Ready m x A') :
    Ready m x (fun i => Parcel.joinsPaid (A i) (A' i)) :=
  (hg.spread hw.material hs).coe.subRat (hg.spread hv.material hs).coe
omit [(i : I) → DecidableEq (D i)] in
theorem claim (hf : CanCall m x f) (hs : Ready m x S) (hw : Ready m x A) (hb : Ready m x B) :
    Ready m x (fun i => Dispatch.claim (A i) (B i)) := by
  refine Ready.together hw.material (hw.redeemed.union ?_)
  apply hb.keep
  intro J j y r a ha _
  let h := hg.via r
  have he := hf.via r
  have ht := hw.material.via r
  exact (h.known he ht ha).and (h.pin (hs.via r) ht (h.entry he ha))
omit [(i : I) → DecidableEq (D i)] in
theorem bonus (hf : CanCall m x f) (hw : Ready m x A) (ha : Ready m x a)
    (hb : Ready m x B) (hc : Ready m x c) :
    Ready m x (fun i => Parcel.bonus (A i) (a i) (B i) (c i)) := by
  have hz : Judge m x (fun i => Parcel.Visible (A i) (a i) (B i)) := by
    apply hb.anyOf
    intro J j y r v hv _
    let h := hg.via r
    exact (hv.setMem (hw.redeemed.via r)).and
      (h.walk (hw.material.via r) (ha.via r) (h.entry (hf.via r) hv))
  exact hz.ite hc (Ready.fixed ..)
end Given
end Tempo.Joint

/-! Breaks -/
namespace Tempo.Joint
open QCode R67 R67.Parcel R67.Parcel.Dispatch Finset
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : I → Scale} {x : I → Word} {l : ∀ i,List (A i)} {r : ∀ i,List (B i)}

theorem Ready.pairList (hl : Ready m x l) (hr : Ready m x r) :
    Ready m x (fun i => l i ×ˢ r i) :=
  hl.concatMap (fun i a => (r i).map (fun b => (a,b))) fun u _ ha _ =>
    (hr.via u).map _ fun v _ hb _ => (ha.via v).zip hb

theorem Ready.breaks (hl : Ready m x l) :
    Ready m x (fun i => Dispatch.breaks (l i)) := by
  have h := Capped.tape hl
  have v := h.list hl.lengthBound
  have z := (v.pair (h.pair v)).list hl.lengthBound
  have hk := z.tame (v:=fun _ => []) (l:=l) (f:=fun _ => addCut)
    (by
      intro i t he
      rw [cut_fold]
      refine ⟨(size_breaks _).le.trans he.length_le,?_⟩
      rintro ⟨a,b,c⟩ hb
      have he' := from_break.mp hb
      have ht := he.length_le
      rw [he',List.length_append,List.length_cons] at ht
      dsimp only
      rw [he'] at he
      exact ⟨⟨by omega,fun _ u => he.subset (List.mem_append.mpr (.inl u))⟩,
        he.subset (List.mem_append.mpr (.inr List.mem_cons_self)),
        by omega,fun _ u => he.subset (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ u)))⟩)
  refine (hl.induct (Ready.nil ..) hk ?_).change fun _ => cut_fold ..
  intro J j y u a t ha ht _
  exact ((Ready.nil ..).zip (ha.zip (ht.map _ fun _ _ hc _ => hc.proj2.proj1))).cons
    (ht.map _ fun v _ hc _ => ((ha.via v).cons hc.proj1).zip hc.proj2)

theorem Circuit.tags {V T : I → Type} [∀ i,QCode (V i)] [∀ i,QCode (T i)]
    [∀ i,DecidableEq (T i)] [∀ i,DecidableEq (A i)] {d : ∀ i,Device (V i) (T i) (A i)}
    (hd : Circuit m x d) (hl : Ready m x l) :
    Ready m x (fun i => Dispatch.tags (d i) (l i)) :=
  (hl.toSet.biUnion _ (fun r _ ha _ => hd.keys r _ ha)).change fun _ => (key_union ..).symm
end Tempo.Joint

/-! DropCheck -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R67.Net Bucket
open Road
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}
variable [∀ i,DecidableEq (G i)]
namespace Given
variable (hg : Given m x g) (hf : CanCall m x f) (hd : Circuit m x dev)
    (hu : CanCall m x U) (hc : Ready m x c) (hs : Ready m x S)
    (hw : Ready m x A) (ha : Ready m x a) (hl : Ready m x l)
include hg hf hd hu hc hs hw ha hl
omit [(i : I) → DecidableEq (D i)] in
theorem qualifies (he : Ready m x cut) :
    Judge m x (fun i => Dispatch.qualifies (dev i) (U i) (c i) (A i) (a i) (l i) (cut i)) := by
  have hz := hd.dst.atValue he.proj1.proj2.proj1
  have hr := hg.pay (hg.pay hw ha he.proj2) he.proj2 hz
  have ht := hg.diffFee hu hw hr
  have hx := hg.bonus hf hr hz (hd.tags he.proj1.proj2.proj2) hc
  have hd' := (hd.fee.atValue he.proj1.proj1).add (hd.value.atValue he.proj1.proj2.proj1)
  have hh := hg.bonus hf hw ha (hd.tags hl) hc
  have hj := ((Ready.fixed m x (4:ℚ)).mul hc).mul (hg.diffRoots hs hw hr)
  exact (hg.can hr.material ha hz).and ((hg.can hr.material ha he.proj2).and
    ((ht.add hx).ratLe ((hd'.add hh).add hj)))
omit [(i : I) → DecidableEq (D i)] in
theorem shortcuts :
    Ready m x (fun i => Dispatch.shortcuts (dev i) (U i) (c i) (A i) (a i) (l i)) :=
  (hl.breaks.pairList hg.points.serial).filter _ fun r _ he _ =>
    (hg.via r).qualifies (hf.via r) (hd.via r) (hu.via r) (hc.via r)
      (hs.via r) (hw.via r) (ha.via r) (hl.via r) he
end Given
end Tempo.Joint

/-! Tapes -/
namespace Tempo.Joint
open QCode
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : I → Scale} {x : I → Word} {l : ∀ i,List (A i)} {n k : I → ℕ}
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
      Refines m x y j → (∀ i,l (j i)=[]) → Ready (m ∘ j) y (fun i => b (j i)))
    (more : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (v : ∀ t,A (j t)) (w : ∀ t,List (A (j t))),
      Ready (m ∘ j) y v → Ready (m ∘ j) y w → (∀ i,l (j i)=v i::w i) → Ready (m ∘ j) y (fun i => b (j i))) :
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
  refine ⟨_,((Small.const _ 6).add hu).add ((Small.const _ 6).add hv),?_⟩
  intro i z h
  cases z with
  | inl a =>
    change (m i).size (0::word a) ≤ _
    rw [Scale.more]
    exact (Nat.add_le_add (by cases m i <;> decide : (m i).volume 0 ≤ 6) (ha _ _ h)).trans (Nat.le_add_right ..)
  | inr b =>
    change (m i).size (1::word b) ≤ _
    rw [Scale.more]
    exact (Nat.add_le_add (by cases m i <;> decide : (m i).volume 1 ≤ 6) (hb _ _ h)).trans (Nat.le_add_left ..)

theorem Capped.ofCode {f : ∀ i,A i → B i} (h : Capped m x q)
    (hf : ∀ i a,word (f i a)=word a) (hp : ∀ i a,p i a → q i (f i a)) :
    Capped m x p := by
  obtain ⟨s,hs,he⟩ := h
  refine ⟨s,hs,fun i a h => ?_⟩
  unfold room
  rw [← hf]
  exact he i _ (hp i a h)
end Tempo.Joint
