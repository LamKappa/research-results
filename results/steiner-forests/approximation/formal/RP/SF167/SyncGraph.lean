import RP.SF167.TimeTrim
import RP.SF167.SyncRow

/-! Greedy -/
namespace Tempo.Joint
open R67 R67.Split Finset QCode
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : I → Scale} {x : I → Word}
    {d : I → Chart} {n : I → ℕ}
    {l : ∀ i,List (A i)} {f : ∀ i,A i → B i} {s : ∀ i,Finset (A i)}

theorem Capped.covers (hd : Small (fun i => (m i).size (x i)) (fun i => (d i).bits))
    (hn : Small (fun i => (m i).size (x i)) n) :
    Capped m x (fun i (v : ℚ) => (d i).covers (m i) (n i) v) := by
  let c := fun i => (d i).grow (n i)
  have hu : Small (fun i => (m i).size (x i)) (fun i => (c i).bits) :=
    hd.add ((Small.const _ 2).mul hn)
  apply (Capped.chart hu).shrink
  intro i v h
  have he : ((d i).grow 0).covers (m i) (n i) v := by
    simpa only [Chart.grow,Chart.covers,pow_zero,mul_one,mul_zero,add_zero] using h
  exact he.exportTo (Nat.zero_add _).le

theorem Ready.numbers {w : I → List ℚ} (hw : Ready m x w) :
    ∃ d : I → Chart,Small (fun i => (m i).size (x i)) (fun i => (d i).bits) ∧
     ∀ i q,q ∈ w i → (d i).accepts (m i) q := by
  choose c he h using (fun i => Chart.common (m i) (word (w i)))
  exact ⟨c,hw.space.mono he,fun i q hq => h i _ (Chart.unwrap_item
    (a:=q) hq List.mem_cons_self)⟩

theorem Ready.rates [∀ i,Fintype (A i)] {p : ∀ i,A i → ℚ} (hp : Ready m x p) :
    ∃ d : I → Chart,Small (fun i => (m i).size (x i)) (fun i => (d i).bits) ∧
     ∀ i a,(d i).accepts (m i) (p i a) := by
  choose c he h using (fun i => Chart.for_table (m i) (p i))
  exact ⟨c,hp.space.mono he,h⟩

theorem Ready.greedy [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)] [∀ i,Fintype (A i)]
    (hu : Ready m x (fun i => (univ : Finset (A i))))
    (hf : CanCall m x f) (hl : Ready m x l) (hs : Ready m x s) :
    Ready m x (fun i => Calc.greedy (f i) (l i) (s i)) := by
  have ht := (Capped.field hu).tame (l:=l) (f:=fun i => fresh (f i)) (v:=s)
    (fun _ _ _ => trivial)
  refine (hl.induct hs ht ?_).change fun _ => one_rep ..
  intro J j y r a b ha hb _
  have he := hb.mapSet (fun i => f (j i)) fun z _ hz => hf (r.comp z) _ hz
  exact ((hf r a ha).setMem he).ite hb (ha.insert hb)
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
open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (D i)] in
theorem pending (hp : Ready m x P) (ha : Ready m x a) :
    Judge m x (fun i => (g i).pending (P i) (a i)) := by
  have hh : Judge m x (fun i => ∃ b ∈ (univ:Finset (V i)),
      (g i).openPair (P i) (a i) b) := by
    apply hg.points.anyOf
    intro J j y r b hb _
    refine ((hg.via r).walk (hp.via r) (ha.via r) hb).neg.and ?_
    have ht := (hg.names.via r).anyOf (fun i d => (g (j i)).ask d=(a (j i),b i)
      ∨ (g (j i)).ask d=(b i,a (j i))) (fun ⦃_ _ _⦄ u _ hd _ =>
        let e := hg.ask (r.comp u) _ hd
        (e.eq (((ha.via r).zip hb).via u)).or (e.eq ((hb.zip (ha.via r)).via u)))
    exact ht.iff fun _ => by simp
  exact hh.iff fun _ => by simp [Net.pending]
omit [(i : I) → DecidableEq (D i)] in
theorem leaders (hp : Ready m x P) (hb : Ready m x B) :
    Ready m x (fun i => Track.representatives (g i) (P i) (B i)) :=
  hg.points.greedy (fun ⦃_ _ _⦄ r _ ha => (hg.via r).block (hp.via r) ha)
    (hg.points.keep _ fun r _ ha _ => (hg.via r).pending (hp.via r) ha).serial hb
end Given
end Tempo.Joint

/-! Leaders -/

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
open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open Rebate

theorem Ready.constantTable {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,Fintype (A i)] {b : ∀ i,B i}
    (hu : Ready m x (fun i => (univ:Finset (A i)))) (hb : Ready m x b) :
    Ready m x (fun i (_ : A i) => b i) :=
  hu.table fun ⦃_ _ _⦄ r _ _ => hb.via r
namespace Public
variable (hh : Public m x g P h)
include hh
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] in
theorem terminal : Ready m x (fun i => finalIds (h i) (P i)) :=
  (hh.prior.union (hh.trace.map (fun _ a => a.2.1)
    (fun _ _ ha _ => ha.proj2.proj1)).toSet).change fun _ => final_eq ..
omit [(i : I) → DecidableEq (D i)] in
theorem refund :
    Ready m x (fun i => Track.read (g i) (h i) (P i)) := by
  have hl := hh.trace
  have hu := hh.graph.points
  have ht := hl.map (fun _ a => 2*a.2.2.2) fun _ _ ha _ =>
    (Ready.fixed _ _ (2:ℚ)).mul ha.proj2.proj2.proj2
  obtain ⟨d,hd,he⟩ := ht.numbers
  have hr := Capped.covers (x:=x) (m:=m) hd hl.lengthBound
  have hw := ((Capped.field hu).pair (Capped.table hu hr)).tame
    (f:=fun i => Rebate.restore (g i)) (l:=fun i => Sweep.report (h i) (P i) 0)
    (v:=fun i => (∅,fun _ => 0))
    (fun i l e => ⟨trivial,fun v => (restore_size (d:=d i) (m:=m i) (g i) l
      (fun u ha => he i _ (List.mem_map_of_mem (e.subset ha))) v).more e.length_le⟩)
  have hz := (Ready.vac m x V).zip (hu.constantTable (Ready.fixed _ _ (0:ℚ)))
  refine (hl.induct hz hw ?_).change (fun _ => restore_eq ..)
  intro J j y r z v ht hv _
  have hS := (hh.graph.via r).leaders ht.proj1 hv.proj1
  apply hS.zip
  apply (hu.via r).table
  intro K k u o a ha
  have hq := (hu.via (r.comp o)).readTable (hv.proj2.via o) ha
  exact hq.add ((ha.setMem (hS.via o)).ite
    ((Ready.fixed _ _ (2:ℚ)).mul (ht.proj2.proj2.proj2.via o)) (Ready.fixed ..))
end Public
end Tempo.Joint

/-! Trial -/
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
open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}

theorem Ready.onRight {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {j : ∀ i,A i ⊕ B i} (hj : Ready m x j) :
    Ready m x (fun i => (j i).isRight) := by
  apply hj.bySum
  · exact fun _ _ _ h => (Ready.fixed _ _ false).change fun i => by rw [h];rfl
  exact fun _ _ _ h => (Ready.fixed _ _ true).change fun i => by rw [h];rfl
omit [(i : I) → DecidableEq (D i)] in
theorem Given.overlay (hg : Given m x g) :
    Given m x (fun i => (g i).overlay) := by
  refine ⟨hg.points,hg.edges.universeSum (hg.points.universeProd hg.points),
    hg.names,?_,hg.ask,fun ⦃_ _ _⦄ _ _ _ => Ready.fixed _ _ 0,hg.codeV,?_⟩
  · intro J j y r u hu
    apply hu.bySum
    · exact fun s _ he hj => (hg.ends (r.comp s) _ he).change fun i => by rw [hj];rfl
    exact fun _ _ hv hj => hv.change fun i => by rw [hj];rfl
  intro i
  change @QCode.codeSum (E i) (V i × V i) (g i).data.codeE
    (@QCode.codePair (V i) (V i) (g i).data.codeV (g i).data.codeV)=_
  rw [hg.codeE,hg.codeV]
namespace Public
variable (hh : Public m x g P h)
include hh
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] in
theorem physical (hu : Ready m x id₁) :
    Ready m x (fun i => (g i).physicalFee (P i) (id₁ i)) := by
  apply hu.bySum
  · exact fun r _ he hj => ((hh.graph.prepay hh.prior).cost r _ he).change
      fun i => by rw [hj];rfl
  exact fun _ _ _ hj => (Ready.fixed _ _ (0:ℚ)).change fun i => by rw [hj];rfl
omit [(i : I) → DecidableEq (D i)] in
theorem virtual (hu : Ready m x id₁) :
    Ready m x (fun i => (g i).virtualFee (h i) (P i) (id₁ i)) := by
  apply hu.bySum
  · exact fun _ _ _ hj => (Ready.fixed _ _ (0:ℚ)).change fun i => by rw [hj];rfl
  exact fun r _ hv hj => ((Ready.fixed _ _ (2:ℚ)).mul
    ((hh.via r).waited hv.proj1 hv.proj2)).change fun i => by rw [hj];rfl
omit [(i : I) → DecidableEq (D i)] in
theorem scaled (hr : ∀ i,(g i).Roster (P i) (h i) (S i) (p i)) (n : ℕ) :
    Given m x (fun i => (g i).scaled (hr i) n) := by
  have ht := hh.graph.overlay
  refine ⟨ht.points,ht.edges,ht.names,ht.ends,ht.ask,?_,ht.codeV,ht.codeE⟩
  intro J j y r z hz
  have h' := hh.via r
  exact ((h'.physical hz).div (Ready.fixed _ _ (rateAt n))).add (h'.virtual hz)
omit [(i : I) → DecidableEq (D i)] in
theorem allowed (hp : Ready m x p) (hu : Ready m x id₁) :
    Judge m x (fun i => (g i).usable (P i) (h i) (p i) (id₁ i)) := by
  have he := hh.graph.overlay.ends.atValue hu
  have hs := hp.function hh.graph.points
  have hv := hh.virtual hu
  exact hu.onRight.flag.imp ((hh.graph.walk hh.terminal he.proj1 he.proj2).and
    ((hv.ratLe (hs.atValue he.proj1)).and (hv.ratLe (hs.atValue he.proj2))))
omit [(i : I) → DecidableEq (D i)] in
theorem trials (hp : Ready m x p) :
    Ready m x (fun i => (g i).menu (P i) (h i) (p i)) :=
  hh.graph.overlay.edges.keep _ fun r _ hu _ => (hh.via r).allowed (hp.via r) hu
omit [(i : I) → DecidableEq (D i)] in
theorem real (hz : Ready m x Z) :
    Ready m x (fun i => ship (P i) (Z i)) := by
  have ht : Ready m x (fun i => (Z i).toLeft) :=
    (hh.graph.edges.keep (fun i e => Sum.inl e ∈ Z i) (fun r _ he _ =>
      (he.left _).setMem (hz.via r))).change fun _ => by ext;simp
  exact ht.diff hh.prior
omit [(i : I) → DecidableEq (D i)] in
theorem deliver (hz : Ready m x Z) :
    Ready m x (fun i => (g i).delivery (h i) (P i) (Z i)) :=
  let t := hh.real hz
  (t.union (hh.replay t)).change fun i => by rw [delivery,union_comm (P i)]
end Public
end Tempo.Joint

/-! Itinerary -/
namespace Tempo.Joint
open QCode Function Finset
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)] {m : I → Scale} {x : I → Word}
    {p : ∀ i,A i → Prop} {f : ∀ i,A i → A i} {a : ∀ i,A i} {n : I → ℕ}

theorem Capped.stages (h : Capped m x p) (hn : Meter m x n) (ha : Ready m x a)
    (he : ∀ i k,k≤n i → p i ((f i)^[k] (a i)))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (b : (i:J) → A (j i)),
      Ready (m ∘ j) y b → (∀ i,p (j i) (b i)) → Ready (m ∘ j) y (fun i => f (j i) (b i))) :
    Ready m x (fun i => Tempo.trail (f i) (n i) (a i)) := by
  have hp := h.pair (h.list hn.small)
  have ht := hp.cycle (f:=fun i => recordStep (f i)) hn (ha.zip (Ready.nil m x A))
    (by
      intro i k hk
      rw [recordTrail,List.nil_append]
      refine ⟨he i k hk,(trail_length ..).le.trans hk,?_⟩
      intro z hz
      obtain ⟨l,hl,rfl⟩ := stamp hz
      exact he i _ (hl.le.trans hk))
    (fun r _ hb hh => (body r _ hb.proj1 (fun i => (hh i).1)).zip
      (hb.proj2.append hb.proj1.unit))
  exact ht.proj2.change fun i => by rw [recordTrail,List.nil_append]

theorem Ready.live [∀ i,DecidableEq (A i)] {s : ∀ i,Finset (A i)} {w : ∀ i,A i → ℚ}
    (hs : Ready m x s) (hw : CanCall m x w) :
    Ready m x (fun i => R67.Split.live (s i) (w i)) :=
  hs.keep _ fun r _ hv _ => (Ready.fixed _ _ 0).ratLt (hw r _ hv)
end Tempo.Joint

/-! SplitRead -/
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
open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open Rebate
variable {key : ∀ i,E i → Finset (V i)} {n : I → ℕ}
    {z : ∀ i,ListState (V i) (E i)} {r₀ : ∀ i, PaidState (V i)}
    {l : ∀ i,List (ListState (V i) (E i))}
namespace Given
variable (hg : Given m x g) (hk : CanCall m x key)
include hg
omit [(i : I) → DecidableEq (D i)] in
theorem face (hf : Ready m x F) (ha : Ready m x a) :
    CanCall m x (fun i => (g i).face (F i) (a i)) :=
  fun ⦃_ _ _⦄ r _ he => ((hg.block hf ha).via r).diff
    ((hg.via r).block ((hf.via r).erase he) (ha.via r))
omit [(i : I) → DecidableEq (D i)] in
theorem partEdges (hf : Ready m x F) (hl : Ready m x L) (hs : Ready m x S) :
    Ready m x (fun i => (g i).partEdges (F i) (L i) (S i)) :=
  hl.keep _ fun r _ he _ =>
    ((hg.via r).block (hf.via r) (hg.ends r _ he).proj1).eq (hs.via r)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem noPrice :
    Ready m x (fun i => Rebate.clear (V i)) :=
  (Ready.vac m x V).zip (hg.points.constantTable (Ready.fixed _ _ (0:ℚ)))
include hk
omit [(i : I) → DecidableEq (D i)] in
theorem panelKeys (hz : Ready m x z) :
    Ready m x (fun i => Rebate.keys (key i) (z i)) :=
  hg.edges.greedy (fun ⦃_ _ _⦄ r _ he => (hz.proj1.proj2.via r).inter (hk r _ he))
    hz.proj1.proj1.serial (Ready.vac ..)
omit [(i : I) → DecidableEq (D i)] in
theorem paidTo (hz : Ready m x z) (hb : Ready m x B) :
    Ready m x (fun i => Calc.winners (key i) (z i).1.1 (z i).1.2 (B i)) := by
  apply hg.points.greedy _ hz.proj1.proj2.serial hb
  intro J j y r a ha
  exact (hz.proj1.proj1.via r).keep _ fun u _ he _ =>
    (ha.via u).setMem (hk (r.comp u) _ he)
omit [(i : I) → DecidableEq (D i)] in
theorem feeOf (ha : Ready m x a) (hz : Ready m x z) :
    Ready m x (fun i => chargeAt (key i) (a i) (z i)) := by
  have hp := hz.proj2.proj1.function hg.points
  have hw := hz.proj2.proj2.function hg.edges
  have hv := hz.proj1.proj2.mapSet (fun i => (z i).2.1) fun r b hb => hp r b hb
  have ht := (hg.panelKeys hk hz).mapSet (fun i => (z i).2.2) fun r b hb => hw r b hb
  exact ((hp.atValue ha).insert (hv.union ht)).minimum (fun _ => insert_nonempty ..)
omit [(i : I) → DecidableEq (D i)] in
theorem slide (ha : Ready m x a) (hz : Ready m x z) :
    Ready m x (fun i => Rebate.slide (key i) (a i) (z i)) := by
  have hp := hz.proj2.proj1.function hg.points
  have hw := hz.proj2.proj2.function hg.edges
  have hr := hg.feeOf hk ha hz
  have hk' := hg.panelKeys hk hz
  have hl : CanCall m x (fun i => dropAll (z i).2.1 (chargeAt (key i) (a i) (z i))) :=
    fun ⦃_ _ _⦄ r b hb => (hp r b hb).subRat (hr.via r)
  have hq : CanCall m x (fun i =>
      cutPrice (z i).2.2 (chargeAt (key i) (a i) (z i)) (Rebate.keys (key i) (z i))) :=
    fun ⦃_ _ _⦄ r b hb => (hw r b hb).subRat
      ((hb.setMem (hk'.via r)).ite (hr.via r) (Ready.fixed ..))
  exact ((hz.proj1.proj1.live hq).zip (hz.proj1.proj2.live hl)).zip
    ((hg.points.table hl).zip (hg.edges.table hq))
omit [(i : I) → DecidableEq (D i)] in
theorem upstairs (ha : Ready m x a) (hz : Ready m x z) (hr : Ready m x r₀) :
    Ready m x (fun i => reverseOne (key i) (a i) (z i) (r₀ i)) := by
  have hs := hg.paidTo hk hz hr.proj1
  have ht := hg.feeOf hk ha hz
  have hw : Ready m x (fun i => award (Calc.winners (key i) (z i).1.1 (z i).1.2 (r₀ i).1)
      (chargeAt (key i) (a i) (z i)) (r₀ i).2) :=
    hg.points.table fun ⦃_ _ _⦄ r _ hv => ((hg.points.via r).readTable (hr.proj2.via r) hv).add
      ((hv.setMem (hs.via r)).ite (ht.via r) (Ready.fixed ..))
  exact (ha.setMem hz.proj1.proj2).ite (hs.zip hw) hg.noPrice
end Given
end Tempo.Joint

/-! Discount -/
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
open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open Rebate
variable {key : ∀ i,E i → Finset (V i)} {n : I → ℕ}
    {z : ∀ i,ListState (V i) (E i)} {r₀ : ∀ i, PaidState (V i)}
    {l : ∀ i,List (ListState (V i) (E i))}
namespace Given
variable (hg : Given m x g) (hk : CanCall m x key)
include hg hk
omit [(i : I) → DecidableEq (D i)] in
theorem descents (ha : Ready m x a) (hz : Ready m x z) (hn : Meter m x n) :
    Ready m x (fun i => trail (Rebate.slide (key i) (a i)) (n i) (z i)) := by
  obtain ⟨u,hu,hp⟩ := hz.proj2.proj1.rates
  obtain ⟨v,hv,hw⟩ := hz.proj2.proj2.rates
  let d := fun i => (u i).combine (v i)
  let c := fun i => (d i).grow (n i)
  have he (i) : controlled (d i) (m i) (z i) :=
    ⟨⟨trivial,trivial⟩,fun a => (hp i a).lift1 _,fun e => (hw i e).lift2 _⟩
  have hh : Small (fun i => (m i).size (x i)) (fun i => (c i).bits) :=
    (hu.add hv).add ((Small.const _ 2).mul hn.small)
  have ht : Capped m x (fun i => controlled (c i) (m i)) :=
    ((Capped.field hg.edges).pair (Capped.field hg.points)).pair
      ((Capped.table hg.points (Capped.chart hh)).pair (Capped.table hg.edges (Capped.chart hh)))
  exact ht.stages hn hz (fun i r h => slides (he i) (key i) (a i) h)
    (fun r _ hs _ => (hg.via r).slide (hk.via r) (ha.via r) hs)
omit [(i : I) → DecidableEq (D i)] in
theorem ascents (ha : Ready m x a) (hl : Ready m x l) :
    Ready m x (fun i => (l i).foldr (reverseOne (key i) (a i)) (Rebate.clear (V i))) := by
  have ht := hl.map (fun i => chargeAt (key i) (a i)) fun r _ hz _ =>
    (hg.via r).feeOf (hk.via r) (ha.via r) hz
  obtain ⟨d,hd,he⟩ := ht.numbers
  have hc := Capped.covers (x:=x) (m:=m) hd hl.lengthBound
  have hw := ((Capped.field hg.points).pair (Capped.table hg.points hc)).tame
    (l:=l) (v:=fun i => Rebate.clear (V i)) (f:=fun i => reverseOne (key i) (a i))
    (fun i t e => ⟨trivial,fun v => (award_size (d:=d i) (m:=m i) (key i) (a i)
      (fun _ hz => he i _ (List.mem_map_of_mem (e.subset hz))) v).more e.length_le⟩)
  exact hl.induct hg.noPrice hw (fun r _ _ hz hu _ =>
    (hg.via r).upstairs (hk.via r) (ha.via r) hz hu)
omit [(i : I) → DecidableEq (D i)] in
theorem discounts (ha : Ready m x a) (hp : Ready m x p) (hw : Ready m x w)
    (hf : Ready m x F) (hs : Ready m x S) :
    Ready m x (fun i => Calc.discounts (key i) (a i) (F i) (S i) (p i) (w i)) := by
  have hz := (hf.zip hs).zip (hp.zip hw)
  have hd := hg.descents hk ha hz (hs.amount.add hf.amount)
  exact (hg.ascents hk ha hd).proj2.change fun i => by rw [fold_eq];rfl
omit hk in
omit [(i : I) → DecidableEq (D i)] in
theorem localPrice (hf : Ready m x F) (hp : Ready m x p) (hu : Ready m x H) :
    Ready m x (fun i => Track.localPrice (g i) (F i) (p i) (H i)) := by
  have ht := hp.function hg.points
  have he := (hg.partEdges hf hf hu).live hg.cost
  have hl := hu.live ht
  apply hu.serial.headOpt.byOption
  · exact fun r h => (hg.noPrice.proj2.via r).change fun i => by
      rw [Track.localPrice,h];rfl
  intro J j y r a ha h
  have h₁ := hg.via r
  have hx := (hu.serial.via r).cheapest (f:=fun i a => -(p (j i) a))
    (fun ⦃_ _ _⦄ t _ hb => (ht (r.comp t) _ hb).negate) ha
  exact (h₁.discounts (h₁.face (hf.via r) hx) hx (hp.via r) h₁.weights (he.via r) (hl.via r)).change
    fun i => by rw [Track.localPrice,h]
omit hk in
omit [(i : I) → DecidableEq (D i)] in
theorem salesPrice (hf : Ready m x F) (hp : Ready m x p) :
    Ready m x (fun i => Track.price (g i) (F i) (p i)) := by
  apply hg.points.table
  intro J j y r a ha
  let z := hg.via r
  exact z.points.readTable (z.localPrice (hf.via r) (hp.via r) (z.block (hf.via r) ha)) ha
end Given
end Tempo.Joint

/-! ForestList -/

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
open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R67.ForestDP Wood
variable {ns : ∀ i,List (Leaf (V i) (E i))} {z : ∀ i,Leaf (V i) (E i)}
    {fp : ∀ i,ForestDP.Input (V i) (E i) ℚ} {vs : ∀ i,List (V i)}
    {s : ∀ i,V i → V i} {other : ∀ i,List (E i)}
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] in
theorem Ready.leaf (ha : Ready m x a) (hb : Ready m x b) (he : Ready m x e) :
    Ready m x (fun i => Leaf.mk (a i) (b i) (e i)) := ha.zip (hb.zip he)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] in
theorem Ready.leafFields (hz : Ready m x z) :
    Ready m x (fun i => ((z i).x,(z i).y,(z i).edge)) := hz
omit [(i : I) → Fintype (E i)] in
theorem Ready.removeAll (hl : Ready m x es) (he : Ready m x e) :
    Ready m x (fun i => ForestDP.removeAll (es i) (e i)) :=
  hl.filter _ (fun r _ ht _ => ht.ne (he.via r))
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (D i)] in
theorem seen (hl : Ready m x es) (ha : Ready m x a) (hb : Ready m x b) :
    Judge m x (fun i => ForestDP.seen (g i).ends univ.serial (es i) (a i) (b i)=true) :=
  (hg.walk hl.toSet ha hb).iff fun _ => (reachable (fun _ => by simp) _ _ _).symm
omit [(i : I) → DecidableEq (D i)] in
theorem keep (hl : Ready m x es) :
    Ready m x (fun i => keepForest (g i).ends univ.serial (es i)) := by
  have ht := Tame.sub hl (fun i => Wood.keepEdge (g i).ends univ.serial)
    (fun _ _ => (subforest ..).length_le) (fun _ _ => (subforest ..).subset)
  refine (hl.induct (Ready.nil m x E) ht ?_).change fun _ => admits ..
  intro J j y r a b ha hb _
  have he := hg.ends r a ha
  exact ((hg.via r).seen hb he.proj1 he.proj2).ite hb (ha.cons hb)
end Given
end Tempo.Joint

/-! Leaves -/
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
open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R67.ForestDP Wood
variable {ns : ∀ i,List (Leaf (V i) (E i))} {z : ∀ i,Leaf (V i) (E i)}
    {fp : ∀ i,ForestDP.Input (V i) (E i) ℚ} {vs : ∀ i,List (V i)}
    {s : ∀ i,V i → V i} {other : ∀ i,List (E i)}
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem orientations (hl : Ready m x es) :
    Ready m x (fun i => ForestDP.orientations (g i).ends (es i)) := by
  apply hl.concatMap
  intro J j y r w hw _
  have ht := hg.ends r w hw
  exact (ht.proj1.leaf ht.proj2 hw).cons (ht.proj2.leaf ht.proj1 hw).unit
omit [(i : I) → DecidableEq (D i)] in
theorem terminal (hl : Ready m x es) (hz : Ready m x z) :
    Judge m x (fun i => ForestDP.terminal (g i).ends (es i) (z i)=true) := by
  have ha := hz.leafFields
  have he := hl.toSet.forAll (fun i e => e=(z i).edge ∨
      ((g i).ends e).1 ≠ (z i).x ∧ ((g i).ends e).2 ≠ (z i).x) fun r _ h _ =>
    let hu := hg.ends r _ h
    (h.eq (ha.proj2.proj2.via r)).or
      ((hu.proj1.ne (ha.proj1.via r)).and (hu.proj2.ne (ha.proj1.via r)))
  exact he.iff fun i => by simp [ForestDP.terminal,List.all_eq_true]
omit [(i : I) → DecidableEq (D i)] in
theorem nextLeaf (hl : Ready m x es) :
    Ready m x (fun i => Wood.nextLeaf (g i).ends (es i)) :=
  ((hg.orientations hl).filterBool (fun i => ForestDP.terminal (g i).ends (es i))
    (fun r _ hz _ => (hg.via r).terminal (hl.via r) hz)).headOpt.change fun _ => List.head?_filter
omit [(i : I) → DecidableEq (D i)] in
theorem rest (hl : Ready m x es) :
    Ready m x (fun i => Wood.remaining (g i).ends (es i)) := by
  apply (hg.nextLeaf hl).byOption
  · exact fun r he => (hl.via r).change fun i => by rw [Wood.remaining,he]
  exact fun r _ hw he => ((hl.via r).removeAll hw.leafFields.proj2.proj2).change
    fun i => by rw [Wood.remaining,he]
omit [(i : I) → DecidableEq (D i)] in
theorem schedule (hl : Ready m x es) :
    Ready m x (fun i => ForestDP.schedule (g i).ends (es i).length (es i)) := by
  have hc : Capped m x (fun i t => List.Sublist t (es i)) :=
    ((Capped.tape hl).list hl.lengthBound).shrink
      fun _ _ h => ⟨h.length_le,fun _ he => h.subset he⟩
  have ht := hc.trail (f:=fun i => Wood.remaining (g i).ends) hl hl (fun _ => List.Sublist.refl _)
    (fun i l he => (fewer (g i).ends l).trans he)
    (fun r _ hs _ => (hg.via r).rest hs)
  exact (ht.concatMap (fun i t => (Wood.nextLeaf (g i).ends t).toList)
    (fun r _ hs _ => ((hg.via r).nextLeaf hs).someList)).change fun _ => leaf_sequence ..
end Given
end Tempo.Joint

/-! LeafPrices -/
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
open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R67.ForestDP Wood
variable {ns : ∀ i,List (Leaf (V i) (E i))} {z : ∀ i,Leaf (V i) (E i)}
    {fp : ∀ i,ForestDP.Input (V i) (E i) ℚ} {vs : ∀ i,List (V i)}
    {s : ∀ i,V i → V i} {other : ∀ i,List (E i)}
structure PeelTime (m : I → Scale) (x : I → Word)
    (fp : ∀ i,ForestDP.Input (V i) (E i) ℚ) : Prop where
  vertices : Ready m x (fun i => (univ:Finset (V i)))
  range : Ready m x (fun i => (univ:Finset (E i)))
  valid : ∀ i,ForestDP.Valid (fp i)
  edge : CanCall m x (fun i => (fp i).ends)
  allowed : CanCall m x (fun i => (fp i).allowed)
  costs : CanCall m x (fun i => (fp i).pairCost)
namespace PeelTime
variable (h₀ : PeelTime m x fp)
include h₀
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem via (r : Refines m x y j) :
    PeelTime (m ∘ j) y (fun i => fp (j i)) :=
  ⟨h₀.vertices.via r,h₀.range.via r,fun _ => h₀.valid _,h₀.edge.via r,
    h₀.allowed.via r,h₀.costs.via r⟩
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem chart :
    ∃ c : I → Chart,Small (fun i => (m i).size (x i)) (fun i => (c i).bits) ∧
    ∀ i e a b,(c i).accepts (m i) ((fp i).pairCost e a b) := by
  have ht := h₀.range.table h₀.costs
  choose d hd he using fun i => Chart.common (m i) (word (fp i).pairCost)
  exact ⟨d,ht.space.mono hd,fun i e a b => he i _
    (insideTable _ _ (insideTable _ _ (insideTable _ _ List.mem_cons_self)))⟩

omit [(i : I) → DecidableEq (E i)] in
theorem cell (hq : Ready m x q) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => q i (a i) (b i)) :=
  hq.cell h₀.vertices h₀.vertices ha hb
omit [(i : I) → DecidableEq (E i)] in
theorem path (hq : Ready m x q) (hz : Ready m x z) (ha : Ready m x a) :
    CanCall m x (fun i => ForestDP.fee (fp i) (q i) (z i) (a i)) := by
  have hx := hz.leafFields.proj1
  have hi := hz.leafFields.proj2.proj2
  have hc := h₀.costs.atValue hi
  have hh := (h₀.edge.atValue hi).proj1.eq hx
  intro J j y r b hb
  have hv := h₀.via r
  exact (hv.cell (hq.via r) (hx.via r) hb).add ((hh.via r).ite
    (hv.cell (hc.via r) hb (ha.via r)) (hv.cell (hc.via r) (ha.via r) hb))
omit [(i : I) → DecidableEq (E i)] in
theorem row (hq : Ready m x q) (hz : Ready m x z) (ha : Ready m x a) :
    Ready m x (fun i => ForestDP.row (fp i) (q i) (z i) (a i)) := by
  have hf := h₀.path hq hz ha
  have hx := hz.leafFields.proj1
  have hb := (h₀.allowed.atValue hx).cheapest hf hx
  exact hb.zip (hf.atValue hb)
omit [(i : I) → DecidableEq (E i)] in
theorem forward (hq : Ready m x q) (hz : Ready m x z) :
    Ready m x (fun i => Wood.forward (fp i) (z i) (q i)) := by
  apply h₀.vertices.square h₀.vertices
  intro J j y r a b ha hb
  have hp := h₀.via r
  have he := hp.row (hq.via r) (hz.via r) hb
  exact (hp.cell (hq.via r) ha hb).add
    ((ha.eq (hz.leafFields.proj2.proj1.via r)).ite he.proj2 (Ready.fixed ..))
omit [(i : I) → DecidableEq (E i)] in
theorem terminal (hq : Ready m x q) :
    Ready m x (fun i => Wood.terminal (fp i) (q i)) :=
  h₀.vertices.table fun ⦃_ _ _⦄ r _ ha =>
    (h₀.allowed r _ ha).cheapest
      (((h₀.vertices.via r).readTable (hq.via r) ha).function (h₀.vertices.via r)) ha
omit [(i : I) → DecidableEq (E i)] in
theorem recover (hq : Ready m x q) (hz : Ready m x z) (hs : Ready m x s) :
    Ready m x (fun i => Wood.recover (fp i) (z i,q i) (s i)) := by
  have hr := h₀.vertices.readTable hs hz.leafFields.proj2.proj1
  have ht := h₀.row hq hz hr
  exact h₀.vertices.table fun ⦃_ _ _⦄ r _ hv =>
    (hv.eq (hz.leafFields.proj1.via r)).ite (ht.proj1.via r)
      ((h₀.vertices.via r).readTable (hs.via r) hv)
end PeelTime
end Tempo.Joint

/-! LeafLedger -/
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
open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R67.ForestDP Wood
variable {ns : ∀ i,List (Leaf (V i) (E i))} {z : ∀ i,Leaf (V i) (E i)}
    {fp : ∀ i,ForestDP.Input (V i) (E i) ℚ} {vs : ∀ i,List (V i)}
    {s : ∀ i,V i → V i} {other : ∀ i,List (E i)}
namespace PeelTime
variable (h₀ : PeelTime m x fp)
include h₀
omit [(i : I) → DecidableEq (E i)] in
theorem prior (hq : Ready m x q) (hl : Ready m x ns) :
    Ready m x (fun i => Wood.prior (fp i) (q i) (ns i)) := by
  obtain ⟨u,hu,hb⟩ := h₀.chart
  obtain ⟨v,hv,hf⟩ := hq.chart
  let d := fun i => (u i).combine (v i)
  let c := fun i => (d i).grow (2*(ns i).reverse.length)
  have ht : Small (fun i => (m i).size (x i)) (fun i => (c i).bits) :=
    (hu.add hv).add ((Small.const _ 2).mul ((Small.const _ 2).mul hl.reverse.lengthBound))
  have hm := Capped.table h₀.vertices (Capped.table h₀.vertices (Capped.chart ht))
  have he := hm.tame (l:=fun i => (ns i).reverse) (v:=q) (f:=fun i => Wood.forward (fp i))
    (by
      intro i t hs a b
      have hg : ∀ e x y,(d i).accepts (m i) ((fp i).pairCost e x y) := fun e x y =>
        (hb i e x y).lift1 _
      have hh : ∀ x y,(d i).accepts (m i) (q i x y) := fun x y => (hf i x y).lift2 _
      exact (table_range hg hh t a b).weaken (Nat.mul_le_mul_left _ hs.length_le))
  exact (hl.reverse.induct hq he (fun r _ _ hz h _ => (h₀.via r).forward h hz)).change
    fun _ => List.foldr_reverse
omit [(i : I) → DecidableEq (E i)] in
theorem solve (hq : Ready m x q) (hl : Ready m x ns) :
    Ready m x (fun i => keyedSolve (fp i) (ns i) (q i)) := by
  have ht : Ready m x (fun i => Wood.rows (fp i) (q i) (ns i)) :=
    hl.breaks.map _ fun r _ hz _ => hz.proj2.proj1.zip
      ((h₀.via r).prior (hq.via r) hz.proj1)
  have hu := h₀.terminal (h₀.prior hq hl)
  have hv := h₀.vertices
  have hb := (Capped.table hv (Capped.uni hv)).tame
    (l:=fun i => Wood.rows (fp i) (q i) (ns i))
    (v:=fun i => Wood.terminal (fp i) (Wood.prior (fp i) (q i) (ns i)))
    (f:=fun i => Wood.recover (fp i)) (fun _ _ _ _ => trivial)
  exact (ht.induct hu hb fun r _ _ hz hs _ =>
    (h₀.via r).recover hz.proj2 hz.proj1 hs).change fun i =>
      peel_eq (h₀.valid i) _ _
end PeelTime
end Tempo.Joint

/-! Trim -/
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
open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R67.ForestDP Wood
variable {ns : ∀ i,List (Leaf (V i) (E i))} {z : ∀ i,Leaf (V i) (E i)}
    {fp : ∀ i,ForestDP.Input (V i) (E i) ℚ} {vs : ∀ i,List (V i)}
    {s : ∀ i,V i → V i} {other : ∀ i,List (E i)}
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (D i)] in
theorem allowedRoot (he : Ready m x es) (hv : Ready m x vs) (hp : Ready m x p) :
    CanCall m x (fun i =>
      (built (g i).ends univ.serial (es i) (vs i) (g i).cost (p i)).allowed) := by
  intro J j y r a ha
  have hs := hp.function hg.points
  apply (hg.points.serial.via r).filterBool
  intro K k w t b hb _
  have h := r.comp t
  have hh := (hg.via h).seen (he.via h) (ha.via t) hb
  have hu := (hb.mem (hv.via h)).or (((hs r a ha).via t).ratLe (hs h _ hb))
  exact (hh.and hu).iff fun i => by simp only [Bool.and_eq_true,decide_eq_true_iff]
omit [(i : I) → DecidableEq (D i)] in
theorem switched (he : Ready m x es)
    (hi : Ready m x e) (ha : Ready m x a) (hb : Ready m x b) :
    Judge m x (fun i =>
      (usedToward (g i).ends univ.serial (es i) (e i) ((g i).ends (e i)).1 (a i) ||
       usedToward (g i).ends univ.serial (es i) (e i) ((g i).ends (e i)).2 (b i))=true) := by
  have hz := hg.ends.atValue hi
  have ht := he.removeAll hi
  exact ((hg.seen ht hz.proj1 ha).neg.or (hg.seen ht hz.proj2 hb).neg).iff
    (fun _ => by simp [usedToward])
omit [(i : I) → DecidableEq (D i)] in
theorem builtCosts (he : Ready m x es) (_hv : Ready m x vs) (hp : Ready m x p) :
    CanCall m x (fun i =>
      (built (g i).ends univ.serial (es i) (vs i) (g i).cost (p i)).pairCost) := by
  have hs := hp.function hg.points
  have h₁ := (Ready.fixed m x (1:ℚ)).add
    (hg.points.serial.map p (fun r v hv _ => hs r v hv)).sum
  intro J j y r i hi
  apply (hg.points.via r).square (hg.points.via r)
  intro K k u t a b ha hb
  have h := r.comp t
  have hh := (hg.via h).switched (he.via h) (hi.via t) ha hb
  exact (ha.eq hb).ite ((hg.cost r i hi).via t) (hh.ite (h₁.via h) (Ready.fixed ..))
omit [(i : I) → DecidableEq (D i)] in
theorem built (he : Ready m x es) (hv : Ready m x vs) (hp : Ready m x p) :
    PeelTime m x (fun i =>
      ForestDP.built (g i).ends univ.serial (es i) (vs i) (g i).cost (p i)) :=
  ⟨hg.points,hg.edges,fun _ => leaves_valid (fun _ => by simp),hg.ends,
    hg.allowedRoot he hv hp,hg.builtCosts he hv hp⟩
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem nodePrice (hv : Ready m x vs) (hp : Ready m x p) :
    Ready m x (fun i => ForestDP.nodePrice (vs i) (p i)) := by
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  have ht := (hg.points.via r).readTable (hp.via r) ha
  exact (ha.eq hb).ite ((ha.mem (hv.via r)).ite (Ready.fixed ..) ht) (Ready.fixed ..)
omit [(i : I) → DecidableEq (D i)] in
theorem winner (he : Ready m x es) (hv : Ready m x vs) (hp : Ready m x p) :
    Ready m x (fun i => ForestDP.winner (g i).ends univ.serial (es i) (vs i) (g i).cost (p i)) :=
  (hg.built he hv hp).solve (hg.nodePrice hv hp) (hg.schedule he)
omit [(i : I) → DecidableEq (D i)] in
theorem reduce (he : Ready m x es) (hv : Ready m x vs) (hp : Ready m x p) :
    Ready m x (fun i => ForestDP.reduce (g i).ends univ.serial (es i) (vs i) (g i).cost (p i)) := by
  have hz := (hg.winner he hv hp).function hg.points
  apply he.filter
  intro J j y r i hi _
  have hh := hg.ends r i hi
  exact (hz r _ hh.proj1).eq (hz r _ hh.proj2)
omit [(i : I) → DecidableEq (D i)] in
theorem settle (he : Ready m x es) (hp : Ready m x p) :
    Ready m x (fun i => ForestDP.settle (g i).ends univ.serial (es i) (g i).cost (p i)) :=
  hg.reduce (hg.keep he) (Ready.nil ..) hp
omit [(i : I) → DecidableEq (D i)] in
theorem settleSet (hf : Ready m x F) (hp : Ready m x p) :
    Ready m x (fun i => Track.beginAt (g i) (F i) (p i)) :=
  (hg.settle hf.serial hp).toSet
omit [(i : I) → DecidableEq (D i)] in
theorem changeBy (hf : Ready m x F) (hp : Ready m x p) (hl : Ready m x L)
    (hs : Ready m x S) :
    Ready m x (fun i => Track.changeBy (g i) (F i) (p i) (L i) (S i)) :=
  (hg.settle ((hg.reduce hf.serial hs.serial hp).append hl.serial) hp).toSet
end Given
end Tempo.Joint
