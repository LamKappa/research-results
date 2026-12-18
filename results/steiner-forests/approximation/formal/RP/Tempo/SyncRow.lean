import RP.Tempo.SyncClip

/-! Tasks -/
namespace Tempo.Joint
open QCode

theorem Ready.search {I : Type} {A B : I → Type}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)] {m : I → Scale} {x : I → Word}
    {l : ∀ i,List (A i)} (hl : Ready m x l) (f : ∀ i,A i → Option (B i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : ∀ t,A (j t),Ready (m ∘ j) y a →
        (∀ i,a i ∈ l (j i)) → Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (l i).findSome? (f i)) :=
  (hl.concatMap (fun i a => (f i a).toList)
    (fun r a ha he => (body r a ha he).someList)).headOpt.change fun _ => search_eq ..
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
open R85.Parcel R85.Parcel.Dispatch R85.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R85.Net Bucket
open Road
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}
variable {R : ∀ i,Finset (D i)} {pr : ∀ i,V i × V i → ℚ}
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem taskGraph :
    Given m x (fun i => (g i).jobGraph) := by
  refine ⟨hg.points,hg.points.universeProd hg.points,hg.names,?_,hg.ask,?_,hg.codeV,?_⟩
  · exact fun ⦃_ _ _⦄ _ _ he => he
  · exact fun ⦃_ _ _⦄ _ _ _ => Ready.fixed _ _ 0
  intro i
  change @QCode.codePair (V i) (V i) (g i).data.codeV (g i).data.codeV = _
  rw [hg.codeV]
omit [(i : I) → DecidableEq (D i)] in
theorem doable (hr : Ready m x R) (hz : Ready m x Z) :
    Judge m x (fun i => Parcel.doable (g i) (R i) (Z i)) := by
  apply Judge.and
  · exact hz.forAll _ fun r _ he _ => (hg.via r).can (hg.edges.via r) he.proj1 he.proj2
  apply hr.forAll
  intro J j y r d hd _
  have hu := hg.ask r d hd
  exact (hg.taskGraph.via r).can (hz.via r) hu.proj1 hu.proj2

theorem outcome (hr : Ready m x R) (n : ℕ) (hp : CanCall m x pr) (hc : Ready m x c) :
    Ready m x (fun i => Parcel.outcome (g i) (R i) n (pr i) (c i)) := by
  have hz := (hg.points.universeProd hg.points).bounded n
  have hu : Ready m x (fun i => commissions (g i) (R i) n) :=
    hz.keep _ fun r _ h _ => (hg.via r).doable (hr.via r) h
  exact (hu.keep _ fun r _ h _ =>
    (h.setSum _ fun t a ha _ => (hp.via r) t a ha).ratLt (hc.via r)).serial.headOpt
end Given
end Tempo.Joint

/-! Deals -/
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
open R85.Parcel R85.Net R85.Parcel.Bucket R85.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.bidFields (hb : Ready m x b₀) :
    Ready m x (fun i => ((b₀ i).buy,(b₀ i).masks,(b₀ i).claim)) := hb
omit [(i : I) → DecidableEq (D i)] in
theorem Ready.probeFields (hq : Ready m x q₀) :
    Ready m x (fun i => ((q₀ i).root,(q₀ i).base,(q₀ i).pool)) := hq
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.stockFields (hz : Ready m x z) :
    Ready m x (fun i => ((z i).buys,(z i).paid,(z i).main)) := hz
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.bid (hp : Ready m x P) (hm : Ready m x M) (hl : Ready m x L) :
    Ready m x (fun i => (⟨P i,M i,L i⟩ : Bid (E i) (D i))) :=
  hp.zip (hm.zip hl)
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.newStock {o : I → Bool} (hp : Ready m x P) (hm : Ready m x M)
    (ho : Ready m x o) :
    Ready m x (fun i => (⟨P i,M i,o i⟩ : Stock (E i) (D i))) :=
  hp.zip (hm.zip ho)
omit [(i : I) → DecidableEq (D i)] in
theorem Ready.newProbe (hr : Ready m x R) (hm : Ready m x M) (hl : Ready m x L) :
    Ready m x (fun i => (⟨R i,M i,L i⟩ : Probe (D i))) :=
  hr.zip (hm.zip hl)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem Given.unitName (hg : Given m x g) (hd : Ready m x d) :
    Ready m x (fun i => Port.unitName (d i)) :=
  hg.names.table fun ⦃_ _ _⦄ r _ ha =>
    (ha.eq (hd.via r)).ite (Ready.fixed ..) (Ready.fixed ..)

theorem Ready.collected (hm : Ready m x M) (hf : CanCall m x f) :
    Ready m x (fun i => Pouch.collected (f i) (M i)) :=
  hm.biUnion _ fun r a ha _ => (hf r a ha).contents
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem Given.useNames (hg : Given m x g) (hp : Ready m x P)
    (hr : Ready m x R) (hm : Ready m x M) :
    Ready m x (fun i => Port.onNames (P i) (R i) (M i)) :=
  hp.bid (hr.mapSet _ (fun r _ hd => (hg.via r).unitName hd)) hm
omit [(i : I) → DecidableEq (V i)] in
theorem Given.column (hg : Given m x g) (hp : Ready m x P)
    (hf : CanCall m x f) (hq : Ready m x q₀) (hz : Ready m x z) :
    Ready m x (fun i => columnOf (P i) (f i) (q₀ i) (z i)) := by
  have ht := hz.stockFields
  have he := ht.proj2.proj2.flag
  exact hg.useNames (ht.proj1.diff hp)
    ((he.ite hq.probeFields.proj1 (Ready.vac ..)).union (ht.proj2.proj1.collected hf))
    ((he.ite hq.probeFields.proj2.proj1 (Ready.vac ..)).union ht.proj2.proj1)
end Tempo.Joint

/-! PerRow -/
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Parcel R85.Net R85.Parcel.Bucket R85.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}
namespace Lane
variable (e : Lane m x g f Y U C)
include e

theorem taskFor (n : ℕ) (hq : Ready m x q₀) (hb : Ready m x B) :
    Ready m x (fun i => Parcel.taskFor (g i) (f i) (Y i) (U i) C n (q₀ i) (B i)) := by
  have hp := hq.probeFields
  have hh := hp.proj2.proj2.diff hb
  have hu := (hp.proj2.proj1.setSum _ fun r a ha _ => e.prizes r a ha).add
    (hb.setSum _ fun r a ha _ => e.prizes r a ha)
  exact e.graph.outcome (hp.proj1.union (hb.collected e.pouch)) n
    (e.graph.amount e.pouch e.rates e.prizes C hh) hu

theorem commissioned (n : ℕ) (hq : Ready m x q₀) (hb : Ready m x B)
    (hy : ∀ i,∀ a ∈ (q₀ i).pool,0 < Y i a)
    (hc : ∀ i,Clean (g i) (f i) (Y i) (U i) C ((q₀ i).pool \ B i)) :
    Ready m x (fun i => (Parcel.taskFor (g i) (f i) (Y i) (U i) C n (q₀ i) (B i)).map
      fun W => loaded (B i) (Dispatch.loads (g i) (f i) (Y i) (U i) C ((q₀ i).pool \ B i) W)) := by
  have hh := hq.probeFields.proj2.proj2.diff hb
  apply (e.taskFor n hq hb).mapOpt
  intro J j y r w hw ht
  have hz := (e.via r).delivery (hh.via r)
    (fun i a ha => hy _ a (mem_sdiff.mp ha).1) (fun _ => hc _) hw
    (fun i => (Parcel.realizes (ht i)).2.1)
  exact hz.proj1.newStock ((hb.via r).union hz.proj2) (Ready.fixed ..)

theorem perRow (n : ℕ) (hq : Ready m x q₀) (hb : Ready m x B)
    (hy : ∀ i,∀ a ∈ (q₀ i).pool,0 < Y i a) :
    Ready m x (fun i => Parcel.perRow (g i) (f i) (Y i) (U i) C n (q₀ i) (B i)) := by
  have hm := hq.probeFields.proj2.proj2.diff hb
  apply (e.alertId hm).byOption
  · intro J j y r ht
    have hh := (e.via r).commissioned n (hq.via r) (hb.via r) (fun _ => hy _)
      (fun i => unflagged.mp (ht i))
    exact hh.change fun i => by dsimp only [Parcel.perRow];rw [ht]
  intro J j y r k hk he
  have h₁ := (e.via r).first (hm.via r) hk (fun i a ha => hy _ a (mem_sdiff.mp ha).1)
  have h₂ := h₁.mapOpt
    (fun i a => (⟨a.1,a.2,false⟩:Stock (E (j i)) (D (j i))))
    (fun _ _ h _ => h.proj1.newStock h.proj2 (Ready.fixed ..))
  exact h₂.change fun i => by dsimp only [Parcel.perRow]; rw [he,Option.map_map];rfl

theorem evaluate (k n : ℕ) (hq : Ready m x q₀)
    (hy : ∀ i,∀ a ∈ (q₀ i).pool,0 < Y i a) :
    Ready m x (fun i => evaluateAll (g i) (f i) (Y i) C k n (U i) (q₀ i)) :=
  (hq.probeFields.proj2.proj2.bounded k).serial.search _ fun r _ hb _ =>
    (e.via r).perRow n (hq.via r) hb fun _ => hy _
end Lane
end Tempo.Joint

/-! Search -/
namespace Tempo.Joint
open QCode
variable {I : Type} {A B : I → Type} [∀ i,QCode (B i)] {m : I → Scale} {x : I → Word}
    {l : ∀ i,List (A i)} {o p : ∀ i,Option (B i)}

theorem Ready.firstChoice (ho : Ready m x o) (hp : Ready m x p) :
    Ready m x (fun i => Tempo.firstChoice (o i) (p i)) := by
  apply ho.byOption
  · exact fun r h => (hp.via r).change fun i => by rw [h];rfl
  exact fun _ _ ha h => ha.some.change fun i => by rw [h];rfl

theorem Ready.fixedSearch {α : Type} (l : List α) (f : ∀ i,α → Option (B i))
    (body : ∀ a ∈ l,Ready m x (fun i => f i a)) :
    Ready m x (fun i => l.findSome? (f i)) := by
  induction l with
  | nil => exact Ready.none ..
  | cons a l ih =>
    have ho := body _ List.mem_cons_self
    have hp := ih fun b h => body b (List.mem_cons_of_mem _ h)
    exact (ho.firstChoice hp).change fun _ => by rw [List.findSome?_cons];rfl

theorem Ready.indexSearch (hl : Ready m x (fun i => List.finRange (l i).length))
    (f : ∀ i,A i → Option (B i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
      ∀ a : ∀ t,Fin (l (j t)).length,Ready (m ∘ j) y a →
      Ready (m ∘ j) y (fun i => f (j i) ((l (j i)).get (a i)))) :
    Ready m x (fun i => (l i).findSome? (f i)) := by
  have hp := hl.search (fun i => (f i) ∘ (l i).get) (fun r a ha _ => body r a ha)
  exact hp.change fun i => by rw [← List.findSome?_map,List.map_get_finRange]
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
open R85.Parcel R85.Net R85.Parcel.Bucket R85.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}
namespace Public
variable (hh : Public m x g P h)
include hh
omit [(i : I) → DecidableEq (D i)] in
theorem time : CanCall m x (fun i => (g i).publicTime (P i) (h i)) :=
  fun ⦃_ _ _⦄ r _ ha => (hh.via r).exposure ha

theorem once (M : Setup) (hb : MenuWord m x u)
    (hl : ∀ i,Law (g i) (P i) (h i) (u i)) (hu : CanCall m x U)
    {w : ∀ i, Finset (D i) × Finset (Mask (D i))} (hw : Ready m x w) :
    Ready m x (fun i => Parcel.once (g i) (P i) (h i) M (u i) (U i) (w i)) := by
  have hlane : Lane m x (fun i => prepaid (g i) (P i)) (fun i => (u i).packet)
      (fun i => (g i).publicTime (P i) (h i)) U M.C :=
    ⟨hh.graph.prepay hh.prior,hb.packet,hh.time,hu⟩
  have hq : Ready m x (fun i => Parcel.ready (u i) (w i).1 (w i).2) :=
    hw.proj1.newProbe hw.proj2 (hh.graph.names.clear hw.proj1 hb.openRows)
  have ht := hlane.evaluate (M.b*M.cap) (M.b*M.jobs) hq
    (fun i a he => Net.exposure_iff.mpr ((hl i).listed (mem_filter.mp he).1))
  exact ht.mapOpt _ fun r _ hz _ =>
    (hh.graph.via r).column (hh.prior.via r) (hb.packet.via r) (hq.via r) hz

theorem tryList (M : Setup) (hb : MenuWord m x u)
    (hl : ∀ i,Law (g i) (P i) (h i) (u i)) (hu : CanCall m x U) :
    Ready m x (fun i => Parcel.tryList (g i) (P i) (h i) M (u i) (U i)) :=
  (hh.entries M).serial.search _ fun r _ hw _ =>
    (hh.via r).once M (hb.via r) (fun _ => hl _) (hu.via r) hw

theorem options (M : Setup) (hb : MenuWord m x u)
    (hl : ∀ i,Law (g i) (P i) (h i) (u i)) (hu : CanCall m x U)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => (Parcel.options (g i) (P i) (h i) (u i)).findSome?
      fun b => Parcel.tryList (g i) (P i) (h i) M b (U i)) := by
  have ha := hh.tryList M hb hl hu
  have hx := hh.tryList M (hh.primary hb) (fun i => (hl i).primary (hp i)) hu
  exact (ha.firstChoice (hx.firstChoice (Ready.none ..))).change fun _ => rfl

theorem search (M : Setup) (hd : Ready m x d) (hu : CanCall m x U)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => Parcel.search (g i) (P i) (h i) M (d i) (U i)) := by
  apply Ready.fixedSearch
  intro a ha
  have hv := hh.menus (Sweep.indexAt a)
  apply hv.enum.indexSearch
  intro J j y r z hz
  exact (hh.via r).options M ((hh.via r).actual (hv.point r z hz) (hd.via r) a)
    (fun i => (actual_list (hp _) (List.mem_range.mp ha) _ (List.get_mem _ (z i))).1)
    (hu.via r) (fun _ => hp _)
end Public
end Tempo.Joint

/-! Image -/
namespace Tempo.Joint
open QCode
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : I → Scale} {x : I → Word} {p : ∀ i,A i → Prop}
    {q : ∀ i,B i → Prop} {w : ∀ i,A i}

theorem Arg.old (p : ∀ i,A i → Prop) (m : I → Scale) (x : I → Word) :
    Refines m x (fun v : Arg p => enriched x v) Arg.i :=
  Fast.left (z:=fun v => word v.a) (Fast.self ..)

theorem Arg.here (p : ∀ i,A i → Prop) (m : I → Scale) (x : I → Word) :
    Ready (m ∘ Arg.i) (fun v : Arg p => enriched x v) (fun v => v.a) :=
  Fast.right (y:=fun v => x v.i) (Fast.self ..)

theorem Capped.image (h : Capped m x p) (f : ∀ i,A i → B i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
      ∀ a : ∀ t,A (j t),Ready (m ∘ j) y a → (∀ i,p (j i) (a i)) →
      Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Capped m x (fun i b => ∃ a,p i a ∧ f i a=b) := by
  obtain ⟨s,hs,hv⟩ := h
  have hu : Measured (fun v : Arg p => (m v.i).size (x v.i)) (m ∘ Arg.i) (fun v => word v.a) :=
    (hs.pull Arg.i).mono (fun v => hv _ _ v.legal)
  have hm : Measured (fun v : Arg p => (m v.i).size (x v.i)) (m ∘ Arg.i) (enriched x) :=
    (Measured.unit (fun v : Arg p => x v.i)).pair_up hu
  have hz := body (Arg.old p m x) _ (Arg.here ..) Arg.legal
  obtain ⟨k,hk⟩ := hz.use.bound hm
  refine ⟨_,Small.pow ((Small.refl _).add (Small.const _ 2)) k,?_⟩
  rintro i b ⟨a,ha,rfl⟩
  exact hk ⟨i,a,ha⟩

theorem Capped.present {q : ∀ i,Option (A i) → Prop} (h : Capped m x q) :
    Capped m x (fun i a => q i (some a)) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨v,hv,fun i a ha => le_trans ?_ (he i _ ha)⟩
  change (m i).size (word a) ≤ (m i).size (0::word a)
  rw [Scale.more]
  exact Nat.le_add_left ..

theorem Capped.getSome (h : Capped m x p) (f : ∀ i,A i → Option (B i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
      ∀ a : ∀ t,A (j t),Ready (m ∘ j) y a → (∀ i,p (j i) (a i)) →
      Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Capped m x (fun i b => ∃ a,p i a ∧ f i a=some b) :=
  (h.image f body).present

theorem Capped.single (hw : Ready m x w) : Capped m x (fun i a => a=w i) :=
  ⟨_,hw.space,fun _ _ h => le_of_eq (congrArg (room _) h)⟩
end Tempo.Joint

/-! Tariffs -/
namespace Tempo.Joint
open QCode Finset
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)] {m : I → Scale}
    {x : I → Word} {a : I → ℚ} {p : ∀ i,A i → ℚ}
    {l : ∀ i,List (A i)} {q : ∀ i,List (A i × ℚ)}
    {M : ∀ i,Finset (A i)} {v : ∀ i,A i}

theorem Ready.priceList (hl : Ready m x l) (hs : CanCall m x p) :
    Ready m x (fun i => Rates.Desk.pack (l i) (p i)) :=
  hl.map _ fun r a ha _ => ha.zip (hs r a ha)
variable [∀ i,DecidableEq (A i)]

theorem Ready.readPrices (hq : Ready m x q) :
    CanCall m x (fun i => Rates.Desk.read (q i)) := by
  intro J j y r a ha
  have ht := CanCall.fixed (m ∘ j) y (fun i => A (j i)) (0:ℚ)
  exact (ht.read_one (hq.via r) ha).change fun _ => (get_price ..).symm

theorem Ready.only (hm : Ready m x M) (hs : CanCall m x p) :
    CanCall m x (fun i (a : A i) => if a ∈ M i then p i a else 0) :=
  fun ⦃_ _ _⦄ r a ha => (ha.setMem (hm.via r)).ite (hs r a ha) (Ready.fixed ..)
end Tempo.Joint

/-! Workshop -/
namespace Tempo.Joint
open QCode Finset Rates Rates.Desk Auction
variable {I J : Type} {T B : I → Type} [∀ i,QCode (T i)] [∀ i,QCode (B i)]
    [∀ i,DecidableEq (T i)] {m : I → Scale}
    {x : I → Word} {j : J → I} {y : J → Word}
    {d : ∀ i,Desk (T i)} {b : ∀ i,Server (T i) (B i)}
    {s v : ∀ i,T i → ℚ} {l : ∀ i,List (T i × ℚ)}
    {w : ∀ i,Trade (T i) (B i)} {h : ∀ i,Buffer (T i) (B i)}
    {c : I → Chart}
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.offerFields (hw : Ready m x w) :
    Ready m x (fun i => ((w i).actual,(w i).names,(w i).cost)) := hw
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.buffer (hh : Ready m x h) :
    Ready m x (fun i => ((h i).seen,(h i).tab,(h i).bought)) := hh
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.newBuffer {n : I → ℕ} {r : ∀ i,List (Trade (T i) (B i))}
    (hn : Ready m x n) (hl : Ready m x l) (hr : Ready m x r) :
    Ready m x (fun i => (⟨n i,l i,r i⟩:Buffer (T i) (B i))) :=
  hn.zip (hl.zip hr)
structure AuctionTime (m : I → Scale) (x : I → Word)
    (d : ∀ i,Desk (T i)) (b : ∀ i,Server (T i) (B i)) : Prop where
  keys : Ready m x (fun i => (d i).keys)
  far : CanCall m x (fun i => (d i).far)
  test : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
    ∀ s : ∀ t,T (j t) → ℚ, CanCall (m ∘ j) y s →
    Ready (m ∘ j) y (fun i => (b (j i)).test (s i))
  level : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
    ∀ s : ∀ t,T (j t) → ℚ, CanCall (m ∘ j) y s →
    CanCall (m ∘ j) y (fun i => (b (j i)).level (s i))
namespace AuctionTime
variable (e : AuctionTime m x d b)
include e
omit [(i : I) → DecidableEq (T i)] in
theorem via (r : Refines m x y j) :
    AuctionTime (m ∘ j) y (fun i => d (j i)) (fun i => b (j i)) :=
  ⟨e.keys.via r,e.far.via r,fun t => e.test (r.comp t),fun t => e.level (r.comp t)⟩
omit [(i : I) → DecidableEq (T i)] in
theorem size : Meter m x (fun i => (d i).size) := e.keys.amount
omit [(i : I) → DecidableEq (T i)] in
theorem rounds : Meter m x (fun i => (d i).rounds) :=
  (Meter.fixed m x ((10^12)^3*2)).mul e.size
omit [(i : I) → DecidableEq (T i)] in
theorem fuel : Meter m x (fun i => (d i).fuel) :=
  (e.size.add (Meter.fixed m x 1)).mul e.rounds
omit [(i : I) → DecidableEq (T i)] in
theorem unit : Ready m x (fun i => (d i).step) :=
  (Ready.fixed m x Rates.ε).div ((Ready.fixed m x (2:ℚ)).mul e.size.ready.coe)

omit [∀ i,DecidableEq (T i)] in
theorem denoms : ∃ c : I → Chart, Small (fun i => (m i).size (x i)) (fun i => (c i).bits) ∧
    ∀ i, Anchored (c i) (m i) (d i) := by
  have ht := (Ready.fixed m x Rates.J).insert
    (e.unit.insert (e.unit.mul (Ready.fixed m x Rates.ε)).singleton)
  obtain ⟨c,he,hc⟩ := ht.setChart
  refine ⟨c,he,fun i => ⟨hc i _ ?_,hc i _ ?_,hc i _ ?_⟩⟩ <;> simp

theorem price (hl : Ready m x l) :
    CanCall m x (fun i => Auction.prices (d i) (l i)) :=
  e.keys.only hl.readPrices

theorem answer (hl : Ready m x l) :
    Ready m x (fun i => response (d i) (b i) (l i)) :=
  e.test (j:=id) (Fast.self m x) _ (e.price hl)

theorem raiseRate (hl : Ready m x l) :
    CanCall m x (fun i => (d i).setRate ((limited (b i)).level (Auction.prices (d i) (l i)))) := by
  have hv := e.level (j:=id) (Fast.self m x) _ (e.price hl)
  intro J j y r a ha
  exact (e.far r a ha).flag.ite (Ready.fixed (m ∘ j) y Rates.ε) (((hv r _ ha).ratMin (Ready.fixed _ _ (1:ℚ))).boundedTrim (fun _ => min_le_right ..))
end AuctionTime
end Tempo.Joint

/-! Buffer -/
namespace Tempo.Joint
open QCode Finset Rates Rates.Desk Auction
variable {I J : Type} {T B : I → Type} [∀ i,QCode (T i)] [∀ i,QCode (B i)]
    [∀ i,DecidableEq (T i)] {m : I → Scale}
    {x : I → Word} {j : J → I} {y : J → Word}
    {d : ∀ i,Desk (T i)} {b : ∀ i,Server (T i) (B i)}
    {s v : ∀ i,T i → ℚ} {l : ∀ i,List (T i × ℚ)}
    {w : ∀ i,Trade (T i) (B i)} {h : ∀ i,Buffer (T i) (B i)}
    {c : I → Chart}
namespace AuctionTime
variable (e : AuctionTime m x d b)
include e

theorem increase (hh : Ready m x h) :
    Ready m x (fun i => Auction.raise (d i) (limited (b i)) (h i)) := by
  have he := hh.buffer
  have hv := e.raiseRate he.proj2.proj1
  refine (he.proj1.addNat (Ready.fixed _ _ 1)).newBuffer
    (e.keys.serial.priceList ?_) he.proj2.proj2
  intro J j y r a ha
  exact (Ready.fixed (m ∘ j) y Rates.J).ratMin
    ((he.proj2.proj1.readPrices r a ha).add ((e.unit.via r).mul (hv r a ha)))

theorem decrease (hh : Ready m x h) (hw : Ready m x w) :
    Ready m x (fun i => Auction.buy (d i) (h i) (w i)) := by
  have he := hh.buffer
  refine he.proj1.newBuffer (e.keys.serial.priceList ?_) (hw.cons he.proj2.proj2)
  intro J j y r a ha
  have ht := he.proj2.proj1.readPrices r a ha
  exact (ha.setMem (hw.offerFields.proj2.proj1.via r)).ite (ht.subRat (e.unit.via r)) ht

theorem next (hh : Ready m x h) :
    Ready m x (fun i => Auction.change (d i) (limited (b i)) (h i)) := by
  have hu : Ready m x (fun i =>
      match response (d i) (b i) (h i).tab with
      | none => Auction.raise (d i) (limited (b i)) (h i)
      | some w => Auction.buy (d i) (h i) w) := by
    apply (e.answer hh.buffer.proj2.proj1).byOption
    · exact fun r he => ((e.increase hh).via r).change fun i => by rw [he]
    exact fun r _ hw he => ((e.via r).decrease (hh.via r) hw).change fun i => by rw [he]
  have hv := (e.rounds.ready.natLe hh.buffer.proj1).neg.iff fun _ => not_le
  exact (hv.ite hu hh).change fun i => by
    rw [by_case,show response (d i) (limited (b i)) _=response (d i) (b i) (h i).tab from rfl]
    cases response (d i) (b i) (h i).tab <;> rfl

theorem fits (hc : Small (fun i => (m i).size (x i)) (fun i => (c i).bits)) :
    Capped m x (fun i (h : Buffer (T i) (B i)) => Stocked (c i) (m i) (d i) (b i) (d i).fuel h) := by
  let z := fun i => (c i).grow (d i).fuel
  have he : Small (fun i => (m i).size (x i)) (fun i => (z i).bits) :=
    hc.add ((Small.const _ 2).mul e.fuel.small)
  have hr : Capped m x (fun i (v : ℚ) => (c i).covers (m i) (d i).fuel v) := by
    apply (Capped.chart he).shrink
    intro i v hv
    have hu : ((c i).grow 0).covers (m i) (d i).fuel v := by
      simpa only [Chart.grow,Chart.covers,pow_zero,mul_one,mul_zero,add_zero] using hv
    exact hu.exportTo (Nat.zero_add _).le
  have ht : Capped m x (fun i => InTable (c i) (m i) (d i) (d i).fuel) :=
    ((Capped.items e.keys).pair hr).list e.size.small
  have ha : Capped m x (fun i => CanBuy (c i) (m i) (d i) (b i) (d i).fuel) :=
    ht.getSome _ fun r _ hl _ => (e.via r).answer hl
  apply ((Capped.nat e.fuel.small).pair (ht.pair (ha.list e.fuel.small))).ofCode
    (f:=fun i b => (b.seen,b.tab,b.bought))
  · exact fun _ _ => rfl
  exact fun _ _ h => h

theorem run :
    Ready m x (fun i => (d i).fast (limited (b i)) (d i).keys.serial) := by
  obtain ⟨c,hc,hd⟩ := e.denoms
  have h₀ : Ready m x (fun i => init (T i) (B i)) :=
    (Ready.fixed m x (0:ℕ)).newBuffer (Ready.nil ..) (Ready.nil ..)
  have hp := (e.fits hc).cycle (f:=fun i => Auction.change (d i) (limited (b i))) e.fuel h₀
    (fun i n hn => (stocked (hd i) (limited (b i)) n).extend hn)
    (fun r _ he _ => (e.via r).next he)
  exact hp.buffer.proj2.proj2.change fun i => by rw [by_count];rfl
end AuctionTime
end Tempo.Joint

/-! Products -/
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
open R85.Parcel R85.Net R85.Parcel.Bucket R85.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}
namespace Public
variable (hh : Public m x g P h)
include hh
omit [(i : I) → DecidableEq (D i)] in
theorem prizes (hs : CanCall m x U) (hc : Ready m x c) :
    CanCall m x (fun i => Parcel.prizes (g i) (P i) (h i) (U i) (c i)) :=
  fun ⦃_ _ _⦄ r a ha => (Ready.fixed _ _ (0:ℚ)).ratMax
    (((hs r a ha).mul ((hh.via r).exposure ha)).subRat (hc.via r))
omit [(i : I) → DecidableEq (D i)] in
theorem accept (hs : CanCall m x U) (hc : Ready m x c) (hb : Ready m x b₀) :
    Ready m x (fun i => acceptedSale (g i) (P i) (h i) (U i) (c i) (b₀ i)) := by
  have hl : Ready m x (fun i => billed (g i) (P i) (h i) (U i) (c i) (b₀ i)) :=
    hb.bidFields.proj2.proj2.keep _ fun r a ha _ =>
      (hc.via r).ratLt ((hs r a ha).mul ((hh.via r).exposure ha))
  exact (hb.bidFields.proj1.bid hb.bidFields.proj2.proj1 hl).zip
    (hl.zip (hh.graph.bill hb.bidFields.proj1))

theorem winners (M : Setup) (hd : Ready m x d) (hs : CanCall m x U) (hc : Ready m x c)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => Parcel.winners (g i) (P i) (h i) M (d i) (U i) (c i)) :=
  (hh.search M hd (hh.prizes hs hc) hp).mapOpt _ fun r _ hv _ =>
    (hh.via r).accept (hs.via r) (hc.via r) hv
omit [(i : I) → DecidableEq (D i)] in
theorem tolerance (ha : ∀ i,((g i).labels (P i) (h i)).Nonempty) :
    Ready m x (fun i => ((g i).counter (P i) (h i) (ha i)).tol) :=
  ((Ready.fixed _ _ Rates.ε).mul (hh.labels.setSum _ fun r _ he _ =>
    (hh.via r).exposure he)).div hh.labels.card.coe
set_option maxRecDepth 4096 in
theorem store (M : Setup) (hd : Ready m x d) (hc : Ready m x c)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (ha : ∀ i,((g i).labels (P i) (h i)).Nonempty) :
    AuctionTime m x (fun i => (g i).counter (P i) (h i) (ha i))
      (fun i => Parcel.output (g i) (P i) (h i) M (d i) (c i)) :=
  by
    refine ⟨hh.labels,?_,?_,?_⟩
    · intro J j y r a ha
      exact Ready.fixed _ _ false
    · intro J j y r s hs
      dsimp only [Parcel.output]
      exact (hh.via r).winners M (hd.via r) hs (hc.via r) fun _ => hp _
    intro J j y r s hs
    dsimp only [Parcel.output]
    exact (hh.via r).direction hs (hd.via r)

theorem shop (M : Setup) (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (ha : ∀ i,((g i).labels (P i) (h i)).Nonempty) :
    AuctionTime m x (fun i => (g i).counter (P i) (h i) (ha i))
      (fun i => M.propose (hp i) (ha i)) := by
  let _ : ∀ i,Nonempty (D i) := fun i => resident (hp i) (ha i)
  exact hh.store M (namesAvailable hh.graph) (hh.tolerance ha) hp ha

theorem purchases (M : Setup) (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (ha : ∀ i,((g i).labels (P i) (h i)).Nonempty) :
    Ready m x (fun i => (g i).purchases (P i) (h i) (ha i) (M.propose (hp i) (ha i))) :=
  (hh.shop M hp ha).run.change fun i =>
    certified_sales (full_prices M (hp i) (ha i))
end Public
end Tempo.Joint

/-! Bids -/
namespace Tempo.Joint
open QCode
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : I → Scale} {x : I → Word} {n : I → ℕ} {k : ∀ i,Fin (n i)}
    {l : ∀ i,List (A i)} {f : ∀ i,Fin (n i) → A i}

theorem Meter.positions (h : Meter m x n) :
    Ready m x (fun i => List.finRange (n i)) :=
  h.list.convert fun _ => (tag_fin _).symm

theorem Meter.ids (h : Meter m x n) :
    Ready m x (fun i => (Finset.univ : Finset (Fin (n i)))) :=
  h.positions.toSet.change fun _ => by ext;simp

theorem Meter.ofFn (h : Meter m x n) (hf : CanCall m x f) :
    Ready m x (fun i => List.ofFn (f i)) :=
  (h.positions.map f fun r a ha _ => hf r a ha).change fun _ => List.ofFn_eq_map.symm

theorem Ready.ofFn {f : ∀ i,Fin (n i) → A i}
    (hl : Ready m x (fun i => List.ofFn (f i))) : CanCall m x f := by
  intro J j y r k hk
  exact ((hl.via r).getOpt hk.value).unwrap fun i => by
    rw [List.getElem?_ofFn,dite_eq_left (k i).isLt]

theorem Meter.ofList {l : ∀ i,List (A i)} (h : Ready m x l) (e : ∀ i,(l i).length=n i) :
    Meter m x n :=
  h.count.change e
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
open R85.Parcel R85.Net R85.Parcel.Bucket R85.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}
open R85.Orders
omit [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] [∀ i,Fintype (E i)]
variable {book : ∀ i,Market (E i) (D i)}

theorem Ready.register (hb : Ready m x book) :
    Ready m x (fun i => ((book i).stop,bookData (book i))) := hb

theorem Ready.fields (hb : Ready m x book) :
    Ready m x (fun i => bookData (book i)) := hb.register.proj2

theorem Ready.papers (hb : Ready m x book) :
    Meter m x (fun i => (book i).count) :=
  Meter.ofList hb.fields.proj1 fun _ => List.length_ofFn

theorem Ready.bidAt (hb : Ready m x book) :
    CanCall m x (fun i => (book i).bid) := hb.fields.proj1.ofFn

theorem Ready.massAt (hb : Ready m x book) :
    CanCall m x (fun i => (book i).mass) := hb.fields.proj2.ofFn

theorem Ready.bindBook (hs : Ready m x (fun i => (book i).stop))
    (hl : Ready m x (fun i => bookData (book i))) :
    Ready m x book := hs.zip hl

theorem Ready.salesBook {xs : ∀ i,List (Sale (E i) (D i))} {n : I → ℕ}
    (hl : Ready m x xs) (hn : Ready m x n) (P : ∀ i,Finset (E i)) :
    Ready m x (fun i => bookData (Sale.exportBook (P i) (xs i) (n i))) := by
  apply Ready.zip
  · apply hl.count.ofFn
    intro J j y r k hk
    exact ((hl.via r).get hk).offerFields.proj1
  exact hl.count.ofFn fun ⦃_ _ _⦄ r _ _ =>
    ((Ready.fixed _ _ (1:ℚ)).div hn.coe).via r

theorem emptyBook (m : I → Scale) (x : I → Word) (E D : I → Type)
    [∀ i,QCode (E i)] [∀ i,QCode (D i)] [∀ i,Fintype (D i)] :
    Ready m x (fun i => bookData (Sale.exportBook (D:=D i) (∅ : Finset (E i)) [] 1)) :=
  (Ready.nil m x (fun i => Sale (E i) (D i))).salesBook (Ready.fixed _ _ 1) _
end Tempo.Joint

/-! BookData -/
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
open R85.Parcel R85.Net R85.Parcel.Bucket R85.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}
open R85.Orders

theorem Public.billing (hh : Public m x g P h)
    (M : Setup) (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (a : ∀ i,(g i).HighRun (P i) (h i)) :
    Ready m x (fun i => bookData (Net.book (a i) (M.propose (hp i)))) := by
  apply hh.labels.inhabited.branch
  · intro J j y r he
    have ht := hh.via r
    have hw := (ht.shop M (fun _ => hp _) he).rounds.ready
    have hu := ht.purchases M (fun _ => hp _) he
    exact (hu.salesBook hw (fun i => (a (j i)).actual)).change fun i => by
      rw [Net.book,dite_eq_left (he i)];rfl
  intro J j y r he
  exact (emptyBook (m ∘ j) y (fun i => E (j i)) (fun i => D (j i))).change fun i => by
    rw [Net.book,dite_eq_right (he i)];rfl
omit [(i : I) → DecidableEq (D i)] in
theorem Given.ordinaryData (hg : Given m x g) (hp : Ready m x P) :
    Public m x g P (fun i => (g i).ordinary (order (E i)) (P i)) :=
  hg.atPrefix hp hg.edges.serial

theorem Given.books (hg : Given m x g) (hp : Ready m x P) (M : Setup) :
    Ready m x (fun i => bookData (M.market (g i) (order (E i)) (P i))) := by
  apply hg.possible.branch
  · intro J j y r ho
    have hh := (hg.ordinaryData hp).via r
    have hw (i) := (g (j i)).ordinary_spec (ho i) (order (E (j i))) (listed _) (P (j i))
    have hz := hh.billing M hw (fun i => Track.upper _ (hw i))
    exact hz.change fun i => by rw [Setup.market,dite_eq_left (And.intro (ho i) (listed _))]
  intro J j y r ho
  exact (emptyBook (m ∘ j) y (fun i => E (j i)) (fun i => D (j i))).change fun i => by
    rw [Setup.market,dite_eq_right (fun h => ho i h.1)]

theorem Given.bids (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => bookData (Orders.row (g i) (order (E i)) (P i))) :=
  hg.books hp (R85.Era.Season.Scene.fixed ())
end Tempo.Joint
