import RP.SF167.TimeSearch
import RP.SF167.SyncLaunch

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
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Parcel R67.Net R67.Parcel.Bucket R67.Parcel.Dispatch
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
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Parcel R67.Net R67.Parcel.Bucket R67.Parcel.Dispatch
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
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Parcel R67.Net R67.Parcel.Bucket R67.Parcel.Dispatch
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
