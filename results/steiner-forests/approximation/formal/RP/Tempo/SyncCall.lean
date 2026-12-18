import RP.Tempo.SyncEvent

/-! Select -/
namespace Tempo.Joint
open Finset QCode R85
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : I → Scale} {x : I → Word} {l : ∀ i,List (A i)} {u : ∀ i,A i}
    {f : ∀ i,A i → ℚ}

theorem Ready.cheapest (hl : Ready m x l) (hf : CanCall m x f) (hu : Ready m x u) :
    Ready m x (fun i => ForestDP.argmin (f i) (l i) (u i)) := by
  have ht : Tame m x u (fun i => (l i).reverse) (fun i => best (f i)) := by
    apply Tame.within (hu.space.add hl.reverse.space)
    intro i t he
    rcases best_found t (f i) (u i) with h|h
    · rw [h];exact Nat.le_add_right ..
    exact (room.member _ (he.subset h)).trans (Nat.le_add_left ..)
  exact (hl.reverse.induct hu ht (fun r a b ha hb _ =>
    ((hf r a ha).ratLt (hf r b hb)).ite ha hb)).change fun _ => Tempo.cheapest ..

theorem Ready.minimum {S : I → Finset ℚ} (h : Ready m x S) (he : ∀ i,(S i).Nonempty) :
    Ready m x (fun i => (S i).min' (he i)) :=
  ((h.serial.least (f:=fun _ => id) fun ⦃_ _ _⦄ _ _ h => h).fromOption
    (Ready.fixed _ _ 0)).change fun i => minimum_set _ (he i)

theorem Ready.head {l : ∀ i,List (A i)} (hl : Ready m x l) (hne : ∀ i,l i≠[]) :
    Ready m x (fun i => (l i).head (hne i)) :=
  hl.headOpt.unwrap fun _ => List.head?_eq_some_head _

theorem Ready.flag {b : I → Bool} (hb : Ready m x b) :
    Judge m x (fun i => b i=true) := hb.eq (Ready.fixed ..)

theorem Judge.bit {p : I → Prop} [DecidablePred p] (hp : Judge m x p) :
    Ready m x (fun i => decide (p i)) :=
  (hp.ite (Ready.fixed _ _ true) (Ready.fixed _ _ false)).change
    fun i => by by_cases h : p i <;> simp [h]

theorem Ready.filterBool (hl : Ready m x l) (p : ∀ i,A i → Bool)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready (m ∘ j) y a → (∀ i,a i ∈ l (j i)) → Judge (m ∘ j) y (fun i => p (j i) (a i)=true)) :
    Ready m x (fun i => (l i).filter (p i)) :=
  (hl.filter (fun i a => p i a=true) body).change fun _ => by simp
end Tempo.Joint

/-! Price -/
namespace Tempo.Joint
open Rates
variable {I : Type} {m : I → Scale} {x : I → Word}
    {s u v f : I → ℚ}

theorem Ready.mix (hu : Ready m x u) (a b : ℚ) :
    Ready m x (fun i => Relay.mix (u i) a b) :=
  (((Ready.fixed m x 1).subRat hu).mul (Ready.fixed _ _ a)).add (hu.mul (Ready.fixed _ _ b))

theorem Ready.piece (hu : Ready m x u) (a : ℚ) (t : Segment) :
    Ready m x (fun i => (t.pick a (u i)).v) :=
  ((hu.subRat (Ready.fixed m x a)).div (Ready.fixed _ _ (t.right-a))).mix t.lo.v t.hi.v

theorem Ready.seek (hu : Ready m x u) (a : ℚ) (l : List Segment) :
    Ready m x (fun i => (Rates.seek (u i) a l).2.v) := by
  induction l generalizing a with
  | nil => exact Ready.fixed m x (0:ℚ)
  | cons t l ih =>
    have hp := hu.ratLe (Ready.fixed _ _ t.right)
    exact (hp.ite (hu.piece a t) (ih t.right)).change fun i => by
      rw [Rates.seek]
      split <;> rfl

theorem Ready.query (hs : Ready m x s) (hf : Ready m x f) (hu : Ready m x u) (t : Tree) :
    Ready m x (fun i => (Tree.lookup (s i) (f i) (u i) t).2.v) := by
  induction t with
  | leaf l => exact hu.seek 0 l
  | price a l r hl hr =>
    exact ((hs.ratLe (Ready.fixed _ _ a)).ite hl hr).change fun i => by
      rw [Tree.lookup];split <;> rfl
  | level a l r hl hr =>
    exact ((hf.ratLe (Ready.fixed _ _ a)).ite hl hr).change fun i => by
      rw [Tree.lookup];split <;> rfl

theorem Ready.offer (hs : Ready m x s) : Ready m x (fun i => Rates.offer (s i)) :=
  (Ready.fixed m x Rates.p).ratMin ((Ready.fixed m x 0).ratMax
    ((hs.subRat (Ready.fixed _ _ (605/1000))).div (Ready.fixed _ _ (472/1000))))

theorem Ready.discount (hs : Ready m x s) : Ready m x (fun i => Rates.u (s i)) :=
  (Ready.fixed m x Rates.p).ratMin ((Ready.fixed m x 0).ratMax
    ((hs.subRat (Ready.fixed _ _ (634/1000))).div (Ready.fixed _ _ (417/1000))))

theorem Ready.decay (hu : Ready m x u) : Ready m x (fun i => Rates.decay (u i)) :=
  (Ready.fixed m x 1).ratMin (((Ready.fixed m x 2).div hu).subRat (Ready.fixed _ _ 1))

theorem Ready.reply (hs : Ready m x s) (hu : Ready m x u) (hv : Ready m x v)
    (st : Rates.State) : Ready m x (fun i => (Rates.reply (s i) (u i) (v i) st).v) := by
  have h := hv.div (hs.subRat hs.discount)
  have ht (b : Bool) := hs.query hu.decay h (Rates.index b st)
  have he := (Ready.fixed m x 1).ratLt hu
  apply (he.ite (ht true) (ht false)).change
  intro i
  rw [reply_eq,Rates.find]
  by_cases q : 1<u i
  · rw [ite_eq_left q,decide_eq_true q];rfl
  rw [ite_eq_right q,decide_eq_false q];rfl
end Tempo.Joint

/-! Table -/
namespace Tempo.Joint
open QCode Finset
variable {I J : Type} {A B R : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,QCode (R i)] [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    {m : I → Scale} {x : I → Word} {f : ∀ i,A i → B i → R i}
    {a : ∀ i,A i} {b : ∀ i,B i}

theorem Ready.square (hl : Ready m x (fun i => (univ:Finset (A i))))
    (hu : Ready m x (fun i => (univ:Finset (B i)))) (f : ∀ i,A i → B i → R i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ (a : ∀ t,A (j t)) (b : ∀ t,B (j t)),Ready (m ∘ j) y a → Ready (m ∘ j) y b →
      Ready (m ∘ j) y (fun i => f (j i) (a i) (b i))) :
    Ready m x f := by
  apply hl.table
  intro J j y r a ha
  apply (hu.via r).table
  intro K k w s b hb
  exact body (r.comp s) _ b (ha.via s) hb

theorem Ready.cell [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]
    (hf : Ready m x f) (hl : Ready m x (fun i => (univ:Finset (A i))))
    (hu : Ready m x (fun i => (univ:Finset (B i)))) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => f i (a i) (b i)) :=
  hu.readTable (hl.readTable hf ha) hb

theorem Ready.chart {z : ∀ i,A i → B i → ℚ} (hf : Ready m x z) :
    ∃ c : I → Chart,Small (fun i => (m i).size (x i)) (fun i => (c i).bits) ∧
    ∀ i a b,(c i).accepts (m i) (z i a b) := by
  choose c he h using (fun i => Chart.common (m i) (word (z i)))
  exact ⟨c,hf.space.mono he,fun i a b => h i _ (insideTable _ _
    (insideTable _ _ List.mem_cons_self))⟩
omit [∀ i,Fintype (A i)] in
theorem Ready.boolFilter {l : ∀ i,List (A i)} (hl : Ready m x l)
    (p : ∀ i,A i → Bool)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ t,A (j t),Ready (m ∘ j) y a → Ready (m ∘ j) y (fun i => p (j i) (a i))) :
    Ready m x (fun i => (l i).filter (p i)) :=
  hl.filterBool p (fun r a ha _ => (body r a ha).flag)
omit [∀ i,Fintype (A i)] [∀ i,Fintype (B i)] in
theorem Ready.mapSet [∀ i,DecidableEq (B i)] {S : ∀ i,Finset (A i)} (h : Ready m x S)
    (f : ∀ i,A i → B i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ t,A (j t),Ready (m ∘ j) y a → Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (S i).image (f i)) :=
  h.image f fun r a ha _ => body r a ha
end Tempo.Joint

/-! Route -/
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
open R85.Net R85.Net.Band R85.Net.Band.Desk
variable {q : ∀ i,V i → V i → ℚ} {z : ∀ i,V i → V i → Note (V i) ℚ}
    {l : ∀ i, Note (V i) ℚ}
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] in
theorem Ready.note {l : ∀ i,List (V i × V i)} {t : I → ℚ}
    (hl : Ready m x l) (ht : Ready m x t) : Ready m x (fun i => Note.mk (l i) (t i)) := hl.zip ht
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] in
theorem Ready.splitNote (hl : Ready m x l) :
    Ready m x (fun i => ((l i).trace,(l i).fee)) := hl
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] in
theorem Ready.fees (hl : Ready m x l) : Ready m x (fun i => (l i).fee) := hl.splitNote.proj2
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] in
theorem Ready.traces (hl : Ready m x l) : Ready m x (fun i => (l i).trace) := hl.splitNote.proj1
namespace Given
omit [(i : I) → DecidableEq (D i)] in
theorem can (hg : Given m x g) (hp : Ready m x P) (ha : Ready m x a) (hb : Ready m x b) :
    Judge m x (fun i => Desk.can (g i) (P i) (a i) (b i) = true) :=
  (hg.walk hp ha hb).iff fun _ => (can_test ..).symm
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] in
theorem prepay (hg : Given m x g) (hp : Ready m x P) :
    Given m x (fun i => Parcel.prepaid (g i) (P i)) :=
  ⟨hg.points,hg.edges,hg.names,hg.ends,hg.ask,
    fun ⦃_ _ _⦄ r a ha => (ha.setMem (hp.via r)).ite (Ready.fixed _ _ 0) (hg.cost r a ha),
    hg.codeV,hg.codeE⟩
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem connection (hg : Given m x g) (he : Ready m x e) (ha : Ready m x a) (hb : Ready m x b) :
    Judge m x (fun i => (g i).ends (e i)=(a i,b i) ∨ (g i).ends (e i)=(b i,a i)) :=
  let ht := hg.ends.atValue he
  (ht.eq (ha.zip hb)).or (ht.eq (hb.zip ha))
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem base (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => baseCost (g i) (P i)) := by
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  unfold baseCost
  apply Ready.minimum
  let s := hg.via r
  apply (hg.bill hp |>.via r).insert
  apply Ready.image _ _ (fun q e he _ => s.cost q e he)
  exact (hp.via r).keep _ fun q _ he _ => (s.via q).connection he (ha.via q) (hb.via q)
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem first (hg : Given m x g) (hq : Ready m x q) :
    Ready m x (fun i => Note.seed (q i)) := by
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  let u := hg.points.via r
  have hr := (hq.via r).cell u u ha hb
  exact (ha.eq hb).ite ((Ready.nil _ y _).note (Ready.fixed _ _ 0))
    (((ha.zip hb).cons (Ready.nil ..)).note hr)
omit [(i : I) → DecidableEq (D i)] in
theorem relax (hg : Given m x g) (hp : Ready m x P) (hq : Ready m x q) (hz : Ready m x z) :
    Ready m x (fun i => Note.relaxStep (q i) (@Finset.serial _ (g i).data.codeV univ)
      (Desk.can (g i) (P i)) (z i)) := by
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  have hs := hg.via r
  have hu := hs.points
  have hl := hu.serial.filterBool (fun i => Desk.can (g (j i)) (P (j i)) (a i))
    fun t _ hv _ => (hs.via t).can (hp.via (r.comp t)) (ha.via t) hv
  have hi := (hg.first hq |>.via r).cell hu hu ha hb
  have he := hl.map (fun i v => Note.front (q (j i)) (a i) v (z (j i) v (b i))) (by
    intro K k u t v hv _
    have h1 := (hz.via (r.comp t)).cell (hu.via t) (hu.via t) hv (hb.via t)
    have h2 := (hq.via (r.comp t)).cell (hu.via t) (hu.via t) (ha.via t) hv
    exact (((ha.via t).zip hv).cons h1.traces).note (h2.add h1.fees))
  have hfee : CanCall (m ∘ j) y (fun i => Note.fee (V:=V (j i)) (R:=ℚ)) :=
    fun ⦃_ _ _⦄ _ _ hv => hv.fees
  exact (he.cheapest hfee hi).change fun i => by rw [hg.codeV];rfl
end Given
end Tempo.Joint

/-! RouteCells -/
namespace Tempo.Joint
open QCode R85 Finset R85.Net.Band R85.Net.Band.Desk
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
open R85.Net
open R85.Net.Band R85.Net.Band.Desk
variable {q : ∀ i,V i → V i → ℚ} {z : ∀ i,V i → V i → Note (V i) ℚ}
    {l : ∀ i, Note (V i) ℚ}
omit [(i : I) → DecidableEq (D i)] in
theorem Given.shortest (hg : Given m x g) (hp : Ready m x P) (hq : Ready m x q) :
    Ready m x (fun i => tripNote (g i) (P i) (q i)) := by
  choose c hc hb using hq.chart
  let N := fun i => (univ:Finset (V i)).serial.length
  have hn := hg.points.serial.lengthBound
  have hv := Capped.uni hg.points
  have hrow : Capped m x (fun i => RowOK (V:=V i) (m i) (c i) (N i)) := by
    have ht := (hv.pair hv).list (hn.add (Small.const _ 1))
    have hf := Capped.chart (m:=m) (x:=x) (d:=fun i => (c i).grow (N i))
      (hc.add ((Small.const _ 2).mul hn))
    obtain ⟨u,hu,ha⟩ := ht.pair hf
    refine ⟨u,hu,?_⟩
    intro i z h
    exact ha i (z.trace,z.fee) ⟨⟨h.1,fun _ _ => ⟨trivial,trivial⟩⟩,h.2⟩
  have hall := Capped.table hg.points (Capped.table hg.points hrow)
  let f := fun i => Note.relaxStep (q i) (@Finset.serial _ (g i).data.codeV univ)
    (Desk.can (g i) (P i))
  refine (hall.iterations (f:=f) hg.points.serial (hg.first hq) ?_ ?_).change ?_
  · intro i r h a b
    unfold f
    rw [iterateRoute]
    have hh := rows_ok (g i) (P i) (hb i) r a b
    exact ⟨hh.1.trans (Nat.succ_le_succ h),hh.2.weaken h⟩
  · exact fun t _ hz _ => (hg.via t).relax (hp.via t) (hq.via t) hz
  intro i
  unfold f
  rw [iterateRoute,length_serial,card_univ];rfl
omit [(i : I) → DecidableEq (D i)] in
theorem Given.routes (hg : Given m x g) (hp : Ready m x P) (hq : Ready m x q) :
    Ready m x (fun i => routeGrid (g i) (P i) (q i)) := by
  have ht := hg.shortest hp hq
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  have hu := hg.points.via r
  exact ((hg.via r).can (hp.via r) ha hb).ite ((ht.via r).cell hu hu ha hb)
    ((Ready.nil _ y _).note ((hq.via r).cell hu hu ha hb))
omit [(i : I) → DecidableEq (D i)] in
theorem Given.direct (hg : Given m x g) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Parcel.direct (g i) (a i) (b i)) :=
  (Ready.fixed m x R85.p).mul
    (((hg.routes hg.edges (hg.base hg.edges)).cell hg.points hg.points ha hb).fees)
end Tempo.Joint

/-! Pages -/
namespace Tempo.Joint
open QCode Finset Tickets
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)] [∀ i,Fintype (B i)]
    {m : I → Scale} {x : I → Word} {S : ∀ i, Finset (A i)}
    {r : ∀ i,A i → RSF.Mask (B i)}
structure Paged (m : I → Scale) (x : I → Word) (z : ∀ i,List (Selection (A i))) : Prop where
  enum : Ready m x (fun i => List.finRange (z i).length)
  point : ∀ ⦃J : Type⦄ ⦃j : J → I⦄ ⦃y : J → Word⦄,Refines m x y j →
    ∀ k : ∀ t,Fin (z (j t)).length, Ready (m ∘ j) y k →
    Offers (m ∘ j) y (fun i => (z (j i)).get (k i))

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
  have ht := (hl.via q).drop (hz.value.addNat (Ready.fixed (m ∘ j) y 1))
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
end Tempo.Joint

/-! Packets -/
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
structure MenuWord (m : I → Scale) (x : I → Word) (b : ∀ i,ListOf (D i)) : Prop where
  openRows : Ready m x (fun i => (b i).enabled)
  packet : CanCall m x (fun i => (b i).packet)
omit [∀ i,DecidableEq (D i)] in
theorem MenuWord.via {b : ∀ i,ListOf (D i)} (hb : MenuWord m x b) (r : Refines m x y j) :
    MenuWord (m ∘ j) y (fun i => b (j i)) :=
  ⟨hb.openRows.via r,hb.packet.via r⟩

theorem reserve (m : I → Scale) (x : I → Word) : Ready m x (fun _ => (univ:Finset R85.Width)) :=
  Ready.fixed .. 
omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem Ready.choosePack {S : ∀ i,Finset (D i)} (hs : Ready m x S) (hd : Ready m x d) :
    Ready m x (fun i => Parcel.choose (d i) (S i)) := by
  apply (reserve m x).table
  intro J j y r a ha
  have ht := hs.serial.via r
  exact (ht.getOpt ha.value).fromOption (ht.headOpt.fromOption (hd.via r))
omit [(i : I) → Fintype (D i)] in
theorem Ready.contents {q : ∀ i,Pouch (D i)} (hq : Ready m x q) :
    Ready m x (fun i => (q i).items) :=
  (reserve m x).image q fun r _ ha _ => (reserve _ _).readTable (hq.via r) ha
namespace Public

theorem cols (hh : Public m x g P h) (n : ℕ) :
    CanCall m x (fun i => Tickets.col (Tempo.Public.family (g i) (P i) (h i) n) Prod.snd) := by
  intro J j y r d hd
  apply ((hh.copies periods n).via r).keep
  intro K k w q a ha _
  have ht := hh.graph.names.via (r.comp q)
  exact (ht.readTable ha.proj2 (hd.via q)).ne (Ready.fixed _ _ 0)

theorem menus (hh : Public m x g P h) (n : ℕ) :
    Paged m x (fun i => sheets (g i) (P i) (h i) n) :=
  (hh.copies periods n).namedPages (r:=fun _ => Prod.snd)
    hh.graph.names (hh.cols n) _ _
variable {z : ∀ i,Tickets.Page (Mask (D i)) (D i)}
    {v : ∀ i,Mask (D i)} {b : ∀ i,ListOf (D i)}

theorem short (hh : Public m x g P h) (n : ℕ) (hz : Offers m x z) (hv : Ready m x v) :
    Ready m x (fun i => shortlist (g i) (P i) (h i) n (z i) (v i)) := by
  apply (hh.rights periods hv).biUnion
  intro J j y r w hw _
  have he : Offers (m ∘ j) y (fun i => z (j i)) := ⟨hz.1.via r,hz.2.via r⟩
  exact (hh.graph.names.via r).channel he ((hh.cols n).via r) ((hv.via r).zip hw)

theorem display (hh : Public m x g P h) (n : ℕ) (hz : Offers m x z) (hd : Ready m x d) :
    MenuWord m x (fun i => Parcel.display (g i) (P i) (h i) n (z i) (d i)) := by
  constructor
  · refine ((hh.shown n).keep (fun i a => ∀ w ∈ Parcel.rights (g i) (P i) (h i) a,
        (a,w) ∈ (z i).kept) ?_).change ?_
    swap
    · intro i
      ext b
      simp only [Parcel.display,Parcel.filterPairs,mem_filter]
    intro J j y r a ha _
    exact ((hh.via r).rights periods ha).forAll _ (fun q _ hb _ =>
      ((ha.via q).zip hb).setMem (hz.1.via (r.comp q)))
  intro J j y r a ha
  have he : Offers (m ∘ j) y (fun i => z (j i)) := ⟨hz.1.via r,hz.2.via r⟩
  exact ((hh.via r).short n he ha).choosePack (hd.via r)

theorem primary (hh : Public m x g P h) (hb : MenuWord m x b) :
    MenuWord m x (fun i => (b i).primary (g i) (P i) (h i)) := by
  constructor
  · exact hb.openRows.keep _ fun r _ ha _ =>
      (Ready.fixed _ _ 1).ratLt ((hh.via r).fraction ha)
  intro J j y r a ha
  have hq := (reserve _ y).readTable (hb.packet r a ha) (Ready.fixed _ _ center)
  exact (reserve _ y).table fun ⦃_ _ _⦄ t _ _ => hq.via t
end Public
end Tempo.Joint

/-! Filter -/
namespace Tempo.Joint
open QCode Finset
variable {I α : Type} {m : I → Scale} {x : I → Word}

theorem Judge.allFixed [Fintype α] (p : I → α → Prop)
    (h : ∀ a,Judge m x (fun i => p i a)) : Judge m x (fun i => ∀ a,p i a) := by
  classical
  have hh (S : Finset α) : Judge m x (fun i => ∀ a ∈ S,p i a) := by
    induction S using Finset.induction_on with
    | empty => exact (Judge.fixed _ _ True).iff fun i => by simp
    | insert a S _ ih =>
      exact ((h a).and ih).iff fun _ => by simp
  exact (hh univ).iff fun _ => by simp

theorem Ready.fixedMap {B : I → Type} [∀ i,QCode (B i)] (l : List α) (f : ∀ i,α → B i)
    (h : ∀ a,Ready m x (fun i => f i a)) :
    Ready m x (fun i => l.map (f i)) := by
  induction l with
  | nil => exact Ready.nil ..
  | cons a l ih => exact (h a).cons ih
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
open R85.Parcel R85.Net
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem Given.endsAt {A : I → Type} [∀ i,QCode (A i)] (hg : Given m x g)
    {f : ∀ i,A i → Pouch (D i)} (hf : CanCall m x f)
    {a : ∀ i,A i} (ha : Ready m x a) {b : I → Arm} (hb : Ready m x b) :
    Ready m x (fun i => (g i).endsAt (f i) (a i,b i)) := by
  have hv := (reserve m x).readTable (hf.atValue ha) hb.proj1
  have hw := hg.ask.atValue hv
  exact hb.proj2.flag.ite hw.proj2 hw.proj1
omit [(i : I) → DecidableEq (D i)] in
theorem Given.near (hg : Given m x g) {t : I → ℚ} (ha : Ready m x a)
    (hb : Ready m x b) (ht : Ready m x t) :
    Judge m x (fun i => closeBy (g i) (a i) (b i) (t i)) :=
  (hg.can hg.edges ha hb).and
    ((hg.direct ha hb).ratLe ((Ready.fixed _ _ R85.p).mul ht))
namespace Public
variable {b : ∀ i,ListOf (D i)} {u : ∀ i,Mask (D i)}
    {z : ∀ i,Tickets.Page (Mask (D i)) (D i)}
omit [(i : I) → DecidableEq (D i)] in
theorem close (hh : Public m x g P h) (hb : MenuWord m x b)
    (hu : Ready m x u) {r : I → ℚ} (hr : Ready m x r) :
    Judge m x (fun i => Parcel.close (prepaid (g i) (P i)) (b i).packet (u i) (r i)) := by
  have hv (a : Arm) := hh.graph.endsAt hb.packet hu (Ready.fixed m x a)
  exact Judge.allFixed _ fun x => Judge.allFixed _ fun y =>
    (hh.graph.prepay hh.prior).near (hv x) (hv y) hr

theorem actual (hh : Public m x g P h) (hz : Offers m x z) (hd : Ready m x d) (j : ℕ) :
    MenuWord m x (fun i => realList (g i) (P i) (h i) j (d i) (z i)) := by
  have hk := hh.display (R85.Sweep.indexAt j) hz hd
  refine ⟨?_,hk.packet⟩
  exact hk.openRows.keep _ (fun r _ hu _ =>
    (hh.via r).close (hk.via r) hu
      ((Ready.fixed _ _ (R85.Sweep.limitAt (R85.Sweep.indexAt j):ℚ)).mul
        ((hh.via r).exposure hu)))
end Public
end Tempo.Joint
