import RP.SF167.TimeVisible
import RP.SF167.SyncLoop

/-! SupplyGraph -/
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
structure Given (m : I → Scale) (x : I → Word) (g : ∀ i,Net (V i) (E i) (D i)) : Prop where
  points : Ready m x (fun i => (univ:Finset (V i)))
  edges : Ready m x (fun i => (univ:Finset (E i)))
  names : Ready m x (fun i => (univ:Finset (D i)))
  ends : CanCall m x (fun i => (g i).ends)
  ask : CanCall m x (fun i => (g i).ask)
  cost : CanCall m x (fun i => (g i).cost)
  codeV : ∀ i,(g i).data.codeV=inferInstanceAs (QCode (V i))
  codeE : ∀ i,(g i).data.codeE=inferInstanceAs (QCode (E i))
namespace Given
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem via (h : Given m x g) (r : Refines m x y j) :
    Given (m ∘ j) y (fun i => g (j i)) :=
  ⟨h.points.via r,h.edges.via r,h.names.via r,h.ends.via r,h.ask.via r,h.cost.via r,
    fun _ => h.codeV _,fun _ => h.codeE _⟩
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem restrict (h : Given m x g) (p : I → Prop) :
    Given (fun t => m t.val) (fun i : Subtype p => x i) (fun i => g i) :=
  h.via (j:=Subtype.val) (Fast.self ..)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem bill (h : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => (g i).bill (P i)) :=
  hp.setSum _ (fun r a ha _ => h.cost r a ha)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem weights (h : Given m x g) :
    Ready m x (fun i => (g i).cost) := h.edges.table h.cost
end Given
namespace Source
open Tempo.Source R67.Input
variable {n : I → ℕ} {u : ∀ i,Instance (n i)} {H : ∀ i,List (Edge (n i))}
    {R : ∀ i,List (Fin (n i) × Fin (n i))} {b : ∀ i,Edge (n i)}

theorem read_edges (h : Ready m x H) :
    Ready m x (fun i => (H i).map Edge.left ++ (H i).map Edge.right) := by
  have h₀ : Ready m x (fun i => (H i).map Edge.left) := by
    apply h.map (fun _ => Edge.left)
    intro J j y r a ha _
    have ht : Ready (m ∘ j) y (fun i => facts (a i)) := ha
    exact ht.proj1.proj1
  have h₁ : Ready m x (fun i => (H i).map Edge.right) := by
    apply h.map (fun _ => Edge.right)
    intro J j y r a ha _
    have ht : Ready (m ∘ j) y (fun i => facts (a i)) := ha
    exact ht.proj1.proj2
  exact h₀.append h₁

theorem core (h : Ready m x (fun i => (u i).edges)) (k : Ready m x (fun i => (u i).needs)) :
    Given m x (fun i => (u i).core) := by
  have hl := k.map (fun _ => Prod.fst) fun _ _ h _ => h.proj1
  have hr := k.map (fun _ => Prod.snd) fun _ _ h _ => h.proj2
  have hs : Ready m x (fun i => (u i).support) :=
    (((read_edges h).append hl).append hr).toSet
  refine ⟨hs.members,h.ids,k.ids,?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro J j y r e he
    have hv : Ready (m ∘ j) y (fun i => facts ((u (j i)).edges.get (e i))) := (h.via r).get he
    exact hv.proj1
  · intro J j y r d hd
    exact (k.via r).get hd
  intro J j y r e he
  have hv : Ready (m ∘ j) y (fun i => facts ((u (j i)).edges.get (e i))) := (h.via r).get he
  exact hv.proj2.proj1.coe.div hv.proj2.proj2.coe

theorem from_word (m : I → Scale) (u : ∀ i,Instance (n i)) :
    Given m (fun i => graphWord (u i)) (fun i => (u i).core) := by
  have he := Ready.start m (fun i => (n i,((u i).edges,(u i).needs)))
  exact core he.proj2.proj1 he.proj2.proj2
end Source
end Tempo.Joint

/-! Explore -/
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
namespace Given
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem step (h : Given m x g) (hp : Ready m x P) (hs : Ready m x S) :
    Ready m x (fun i => (g i).stepSet (P i) (S i)) := by
  apply hs.union
  apply hp.biUnion (fun i e => if ((g i).ends e).1 ∈ S i ∨ ((g i).ends e).2 ∈ S i
      then {((g i).ends e).1,((g i).ends e).2} else ∅)
  intro J j y r z hz _
  have hu := h.ends r z hz
  have he := (hu.proj1.setMem (hs.via r)).or (hu.proj2.setMem (hs.via r))
  exact he.ite (hu.proj1.insert hu.proj2.singleton) (Ready.vac ..)
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem found (h : Given m x g) (hp : Ready m x P) (ha : Ready m x a) :
    Ready m x (fun i => (g i).findSet (P i) (a i) (Fintype.card (V i))) := by
  obtain ⟨n,hn,he⟩ := ready_domain m x h.points
  have hm := h.points.serial.repeat (w:=fun i => (g i).stepSet (P i))
    ha.singleton hn (fun i _ _ => he i _) fun r _ hb _ => (h.via r).step (hp.via r) hb
  apply hm.change
  intro i
  rw [length_serial,card_univ]
  induction Fintype.card (V i) with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Net.findSet,ih]
omit [(i : I) → DecidableEq (D i)] in
theorem walk (h : Given m x g) (hp : Ready m x P) (ha : Ready m x a) (hb : Ready m x b) :
    Judge m x (fun i => (g i).walk (P i) (a i) (b i)) :=
  (hb.setMem (h.found hp ha)).iff fun _ => Net.reach_iff
omit [(i : I) → DecidableEq (D i)] in
theorem serves (h : Given m x g) (hp : Ready m x P) :
    Judge m x (fun i => (g i).serves (P i)) := by
  have hh := h.names.forAll (fun i d =>
    (g i).walk (P i) ((g i).ask d).1 ((g i).ask d).2) (by
      intro J j y r z hz _
      have hv := h.ask r z hz
      exact (h.via r).walk (hp.via r) hv.proj1 hv.proj2)
  exact hh.iff fun _ => by simp [Net.serves]
omit [(i : I) → DecidableEq (D i)] in
theorem complete (h : Given m x g) (hp : Ready m x P) (hf : Ready m x F) :
    Judge m x (fun i => (g i).completes (P i) (F i)) := h.serves (hp.union hf)
omit [(i : I) → DecidableEq (D i)] in
theorem possible (h : Given m x g) :
    Judge m x (fun i => (g i).possible) := h.serves h.edges
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem free (h : Given m x g) : Ready m x (fun i => (g i).free) :=
  h.edges.keep _ fun r a ha _ => (h.cost r a ha).eq (Ready.fixed _ _ (0:ℚ))
omit [(i : I) → DecidableEq (D i)] in
theorem block (h : Given m x g) (hp : Ready m x P) (ha : Ready m x a) :
    Ready m x (fun i => (g i).block (P i) (a i)) :=
  h.points.keep (fun i v => (g i).walk (P i) v (a i))
    fun r _ hv _ => (h.via r).walk (hp.via r) hv (ha.via r)
omit [(i : I) → DecidableEq (D i)] in
theorem parts (h : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => (g i).parts (P i)) :=
  h.points.image _ fun r _ ha _ => (h.via r).block (hp.via r) ha
end Given
end Tempo.Joint

/-! Cuts -/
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

theorem Ready.xor {a b : I → Bit} (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => a i - b i) := by
  refine ((ha.eq hb).ite (Ready.fixed _ _ (0:Bit)) (Ready.fixed _ _ 1)).change ?_
  intro i
  split
  · next he => rw [he,sub_self]
  exact ((bit_cases _).resolve_left (mt sub_eq_zero.mp ‹a i ≠ b i›)).symm
omit [(i : I) → Fintype (V i)] in
theorem Ready.tag (hs : Ready m x S) (ha : Ready m x a) :
    Ready m x (fun i => Net.tag (S i) (a i)) :=
  (ha.setMem hs).ite (Ready.fixed _ _ 1) (Ready.fixed _ _ 0)
namespace Given
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem signature (h : Given m x g) (hs : Ready m x S) :
    Ready m x (fun i => (g i).sig (Net.tag (S i))) := by
  apply h.names.table
  intro J j y r d hd
  have he := h.ask r d hd
  exact ((hs.via r).tag he.proj1).xor ((hs.via r).tag he.proj2)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem emptyMask (h : Given m x g) :
    Ready m x (fun i => (0 : D i → Bit)) :=
  h.names.table (CanCall.fixed _ _ D (0:Bit))
omit [(i : I) → DecidableEq (D i)] in
theorem active (h : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => (g i).active (P i)) := by
  apply (h.parts hp).keep
  intro J j y r U hu _
  exact ((h.via r).signature hu).ne (h.emptyMask.via r)
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem cap (h : Given m x g) (hs : Ready m x S) (he : Ready m x e) :
    Ready m x (fun i => (g i).cap (Net.tag (S i)) (e i)) := by
  have ht := h.ends.atValue he
  have hh := (hs.tag ht.proj1).xor (hs.tag ht.proj2)
  exact (hh.eq (Ready.fixed _ _ 0)).ite (Ready.fixed _ _ 0) (Ready.fixed _ _ 1)
omit [(i : I) → DecidableEq (D i)] in
theorem load (h : Given m x g) (hp : Ready m x P) (he : Ready m x e) :
    Ready m x (fun i => (g i).load (P i) (e i)) :=
  (h.active hp).setSum _ (fun r _ hs _ => (h.via r).cap hs (he.via r))
variable {w : ∀ i,E i → ℚ} {z : I → ℚ}
omit [(i : I) → DecidableEq (D i)] in
theorem timeTo (h : Given m x g) (hp : Ready m x P)
    (hw : CanCall m x w) (he : Ready m x e) :
    Ready m x (fun i => (g i).timeTo (P i) (w i) (e i)) :=
  (hw.atValue he).div (h.load hp he)
omit [(i : I) → DecidableEq (D i)] in
theorem eligible (h : Given m x g) (hp : Ready m x P)
    (hw : CanCall m x w) (he : Ready m x e) :
    Judge m x (fun i => (g i).eligible (P i) (w i) (e i)) := by
  have ht := h.ends.atValue he
  have h0 := Ready.fixed m x (0:ℚ)
  have h1 := (h0.ratLe (h.load hp he)).and ((h.load hp he).ne h0)
  have hh : Judge m x (fun i => 0 < (g i).load (P i) (e i)) :=
    h1.iff fun _ => by rw [lt_iff_le_and_ne,ne_comm]
  exact (h.walk hp ht.proj1 ht.proj2).neg.and (((hw.atValue he).eq h0).or hh)
omit [(i : I) → DecidableEq (D i)] in
theorem updated (h : Given m x g) (hp : Ready m x P)
    (hw : CanCall m x w) (hz : Ready m x z) :
    Ready m x (fun i => (g i).updated (P i) (w i) (z i)) := by
  apply h.edges.table
  intro J j y r e he
  exact (hw r e he).subRat ((hz.via r).mul ((h.via r).load (hp.via r) he))
end Given
end Tempo.Joint

/-! Evolve -/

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
variable {es : ∀ i,List (E i)} {w : ∀ i,E i → ℚ}
namespace Given
omit [(i : I) → DecidableEq (D i)] in
theorem choose (h : Given m x g) (hl : Ready m x es) (hp : Ready m x P)
    (hw : CanCall m x w) :
    Ready m x (fun i => (g i).chooseEdge (es i) (P i) (w i)) := by
  have ht : Ready m x (fun i => (g i).candidates (es i) (P i) (w i)) :=
    hl.filter (fun i => (g i).eligible (P i) (w i))
      (fun r _ ha _ => (h.via r).eligible (hp.via r) (hw.via r) ha)
  exact ht.least (f:=fun i => (g i).timeTo (P i) (w i))
    fun ⦃_ _ _⦄ r _ he => (h.via r).timeTo (hp.via r) (hw.via r) he
variable {s : ∀ i,Sweep.State (E i)}
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem seed (h : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => Sweep.initial (g i) (P i)) :=
  (hp.zip h.weights).zip ((Ready.fixed m x (0:ℚ)).zip (Ready.nil m x (fun i => Sweep.Line (E i))))
omit [(i : I) → DecidableEq (D i)] in
theorem tick (h : Given m x g) (hz : Ready m x s) (he : Ready m x e) :
    Ready m x (fun i => Sweep.appendOne (g i) (s i) (e i)) := by
  have hw := hz.proj1.proj2.function h.edges
  have ht := h.timeTo hz.proj1.proj1 hw he
  have hr := h.updated hz.proj1.proj1 hw ht
  have hv := hz.proj1.proj1.zip (he.zip (hz.proj2.proj1.zip ht))
  exact ((he.insert hz.proj1.proj1).zip hr).zip ((hz.proj2.proj1.add ht).zip
    (hz.proj2.proj2.append (hv.cons (Ready.nil m x (fun i => Sweep.Line (E i))))))
omit [(i : I) → DecidableEq (D i)] in
theorem next (h : Given m x g) (hl : Ready m x es) (hz : Ready m x s) :
    Ready m x (fun i => Sweep.inc (g i) (es i) (s i)) := by
  have hv := h.choose hl hz.proj1.proj1 (hz.proj1.proj2.function h.edges)
  unfold Sweep.inc
  refine (h.serves hz.proj1.proj1).ite hz ?_
  apply hv.byOption
  · intro J j y r hn
    exact (hz.via r).change fun i => by rw [hn]
  intro J j y r a ha he
  exact ((h.via r).tick (hz.via r) ha).change fun i => by rw [he]
end Given
end Tempo.Joint

/-! BoundedHistory -/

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
namespace Given
variable {es : ∀ i,List (E i)}
omit [∀ i,DecidableEq (D i)] in
theorem entire (h : Given m x g) (hp : Ready m x P) (hl : Ready m x es) :
    Ready m x (fun i =>
      (Sweep.inc (g i) (es i))^[(univ : Finset (E i)).serial.length]
        (Sweep.initial (g i) (P i))) := by
  choose c hc hw using (fun i => Chart.for_table (m i) (g i).cost)
  have h₀ := h.weights.space.mono hc
  have hn := h.edges.serial.lengthBound
  let lim := fun i => (univ:Finset (E i)).serial.length
  have h1 := h₀.add ((Small.const _ 2).mul hn)
  have he : Capped m x (fun i (v:ℚ) => ((c i).grow (lim i)).accepts (m i) v) :=
    Capped.chart h1
  have hf := Capped.field h.edges
  have ht := hf.pair ((Capped.uni h.edges).pair (he.pair he))
  have hq : Capped m x (fun i => Sweep.Paid (m i) (c i) (lim i) (E:=E i)) :=
    (hf.pair (Capped.table h.edges he)).pair (he.pair (ht.list hn))
  exact hq.iterations (f:=fun i => Sweep.inc (g i) (es i))
    h.edges.serial (h.seed hp)
    (fun i _ ht => (Sweep.paid _ _ _ (hw i) _).weaken ht)
    (fun r _ hs _ => (h.via r).next (hl.via r) hs)
omit [(i : I) → DecidableEq (D i)] in
theorem history (h : Given m x g) (hp : Ready m x P) (hl : Ready m x es) :
    Ready m x (fun i => Sweep.report ((g i).ordinary (es i) (P i)) (P i) 0) := by
  apply (h.entire hp hl).proj2.proj2.change
  intro i
  rw [Sweep.count,length_serial,card_univ]
  rfl
end Given
end Tempo.Joint

/-! Replay -/
namespace Tempo.Joint
open QCode Finset R67

theorem Ready.reverse {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : I → Scale} {x : I → Word} {l : ∀ i,List (A i)} (hl : Ready m x l) :
    Ready m x (fun i => (l i).reverse) := by
  have hb := Tame.sub hl (fun _ a b => b ++ [a])
    (by intro i t;rw [rev_append,List.length_reverse])
    (by intro i t v;rw [rev_append,List.mem_reverse];exact id)
  exact (hl.induct (Ready.nil m x A) hb (fun _ _ _ ha hb _ =>
    hb.append (ha.cons (Ready.nil ..)))).change fun _ => rev_append _

theorem Ready.erase {I : Type} {A : I → Type} [∀ i,QCode (A i)] [∀ i,DecidableEq (A i)]
    {m : I → Scale} {x : I → Word} {S : ∀ i,Finset (A i)} {a : ∀ i,A i}
    (h : Ready m x S) (ha : Ready m x a) :
    Ready m x (fun i => (S i).erase (a i)) :=
  (h.diff ha.singleton).change fun _ => by ext;simp [and_comm]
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
omit [(i : I) → DecidableEq (D i)] in
theorem Given.prune (hg : Given m x g) (hl : Ready m x es) (hp : Ready m x P) :
    Ready m x (fun i => (g i).prune (es i) (P i)) := by
  have ht : Tame m x P (fun i => (es i).reverse) (fun i => Sweep.strip (g i)) :=
    (Capped.field hg.edges).tame (fun _ _ _ => trivial)
  exact (hl.reverse.induct hp ht (fun r _ _ he hq _ =>
    ((hg.via r).serves (hq.erase he)).ite (hq.erase he) hq)).change
    fun _ => Sweep.strip_all ..
structure Public (m : I → Scale) (x : I → Word) (g : ∀ i,Net (V i) (E i) (D i))
    (P : ∀ i,Finset (E i)) (h : ∀ i,History (E i)) : Prop where
  graph : Given m x g
  prior : Ready m x P
  trace : Ready m x (fun i => Sweep.report (h i) (P i) 0)
omit [(i : I) → DecidableEq (D i)] in
theorem Given.atPrefix (hg : Given m x g) (hp : Ready m x P) (hl : Ready m x es) :
    Public m x g P (fun i => (g i).ordinary (es i) (P i)) :=
  ⟨hg,hp,hg.history hp hl⟩
namespace Public
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] in
theorem via (hh : Public m x g P h) (r : Refines m x y j) :
    Public (m ∘ j) y (fun i => g (j i)) (fun i => P (j i)) (fun i => h (j i)) :=
  ⟨hh.graph.via r,hh.prior.via r,hh.trace.via r⟩
omit [(i : I) → DecidableEq (D i)] in
theorem replay (hh : Public m x g P h) (hf : Ready m x F) :
    Ready m x (fun i => (g i).replay (h i) (F i ∪ P i)) := by
  have ht : Tame m x (fun _ => ∅) (fun i => Sweep.report (h i) (P i) 0)
      (fun i => Sweep.undo (g i) (F i)) :=
    (Capped.field hh.graph.edges).tame (fun _ _ _ => trivial)
  refine (hh.trace.induct (Ready.vac m x E) ht ?_).change (fun _ => Sweep.undo_all ..)
  intro J j y r z A hz ha _
  have hb := (hf.via r).union hz.proj1
  exact ((hh.graph.via r).complete hb ha).ite ha (hz.proj2.proj1.insert ha)
omit [(i : I) → DecidableEq (D i)] in
theorem volume (hh : Public m x g P h) :
    Ready m x (fun i => (g i).volume (h i) (P i)) := by
  have ht := hh.trace.map
    (fun i a => a.2.2.2*((((g i).active a.1).card):ℚ))
    (fun r _ ha _ => ha.proj2.proj2.proj2.mul ((hh.graph.via r).active ha.proj1).card.coe)
  exact ht.sum.change fun _ => Sweep.duration ..
end Public
omit [(i : I) → DecidableEq (D i)] in
theorem Given.pre (hg : Given m x g) (hl : Ready m x es) :
    Ready m x (fun i => Solver.pre (g i) (es i)) := by
  have ho := (hg.atPrefix hg.free hl).replay (Ready.vac m x E)
  apply hg.prune hl
  apply hg.free.union
  exact ho.change fun _ => by rw [empty_union];rfl
omit [(i : I) → DecidableEq (D i)] in
theorem Given.guard (hg : Given m x g) (hl : Ready m x es) :
    Judge m x (fun i => Solver.passes (g i) (es i)=true) :=
  ((hg.bill (hg.pre hl)).ratLe
    ((Ready.fixed m x R67.r).mul (hg.atPrefix hg.free hl).volume)).iff
      fun _ => decide_eq_true_iff.symm
end Tempo.Joint

/-! Dictionary -/
namespace Tempo.Joint
open Finset QCode R67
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
namespace Given
omit [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] in
theorem tag (hg : Given m x g) (hs : Ready m x S) :
    Ready m x (fun i => Net.tag (S i)) :=
  hg.points.table fun ⦃_ _ _⦄ r _ ha => (hs.via r).tag ha
omit [(i : I) → DecidableEq (D i)] in
theorem batch (hg : Given m x g) (hp : Ready m x P) {s t : I → ℚ}
    (hs : Ready m x s) (ht : Ready m x t) :
    Ready m x (fun i => (g i).batch (P i) (s i) (t i)) := by
  have h0 : Judge m x (fun i => 0<t i) :=
    (ht.ratLe (Ready.fixed _ _ 0)).neg.iff fun _ => not_le
  apply h0.cases
  · let p := fun i => 0<t i
    let W := fun i : Subtype p => (g i).active (P i)
    have ht' := (hg.active hp).restrict p
    have hh := ht'.serial.map (fun i a =>
      (Net.tag a,s i.val,t i.val)) (fun r _ ha _ =>
        ((hg.restrict p).via r |>.tag ha).zip (((hs.restrict p).via r).zip ((ht.restrict p).via r)))
    refine hh.convert ?_
    intro i
    rw [Net.batch,dite_eq_left i.property,hg.codeV]
    conv_rhs => rw [← link_map stampParts _ (fun _ => rfl),List.map_map]
    rfl
  · apply (Ready.nil _ _ _).change
    intro i
    rw [Net.batch,dite_eq_right i.property]
omit [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] in
theorem sig {l : ∀ i,V i → Bit} (hg : Given m x g) (hl : Ready m x l) :
    Ready m x (fun i => (g i).sig (l i)) := by
  have hw := hl.function hg.points
  apply hg.names.table
  intro J j y r d hd
  have he := hg.ask r d hd
  exact (hw r _ he.proj1).xor (hw r _ he.proj2)
end Given
namespace Public
variable {u : ∀ i,Mask (D i)}
omit [(i : I) → DecidableEq (D i)] in
theorem records (hh : Public m x g P h) :
    Ready m x (fun i => (g i).records (h i) (P i) 0) := by
  have hw := hh.trace.map (fun i v => (g i).batch v.1 v.2.2.1 v.2.2.2)
    (fun r _ hv _ => (hh.graph.via r).batch hv.proj1 hv.proj2.proj2.proj1 hv.proj2.proj2.proj2)
  exact hw.flatten.change fun _ => Sweep.entries ..
omit [(i : I) → DecidableEq (D i)] in
theorem labels (hh : Public m x g P h) :
    Ready m x (fun i => (g i).labels (P i) (h i)) := by
  apply hh.records.ids.image
  intro J j y r b hb _
  have hz := (hh.records.via r).get hb
  have hv : Ready (m ∘ j) y (fun i => stampParts (((g (j i)).records (h (j i)) (P (j i)) 0).get (b i))) := hz
  exact (hh.graph.via r).sig hv.proj1
omit [(i : I) → DecidableEq (D i)] in
theorem exposure (hh : Public m x g P h) (hu : Ready m x u) :
    Ready m x (fun i => (g i).publicTime (P i) (h i) (u i)) := by
  have hr := hh.records
  have hf := hr.ids.keep
    (fun i b => (g i).sig ((((g i).records (h i) (P i) 0).get b).cut) = u i)
    (by
      intro J j y r b hb _
      have hz := (hr.via r).get hb
      have hv : Ready (m ∘ j) y (fun i => stampParts
        (((g (j i)).records (h (j i)) (P (j i)) 0).get (b i))) := hz
      exact ((hh.graph.via r).sig hv.proj1).eq (hu.via r))
  apply hf.setSum
  intro J j y r b hb _
  have hv : Ready (m ∘ j) y (fun i => stampParts
      (((g (j i)).records (h (j i)) (P (j i)) 0).get (b i))) := (hr.via r).get hb
  exact hv.proj2.proj2
omit [∀ i,DecidableEq (D i)] in
theorem waited (hh : Public m x g P h) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => (g i).untilJoined (h i) (P i) (a i) (b i)) := by
  have ht := hh.trace.map
    (fun i z => if (g i).walk z.1 (a i) (b i) then 0 else z.2.2.2)
    (fun r _ hz _ => ((hh.graph.via r).walk hz.proj1 (ha.via r) (hb.via r)).ite
      (Ready.fixed _ _ 0) hz.proj2.proj2.proj2)
  exact ht.sum.change fun _ => Sweep.joined ..
end Public
end Tempo.Joint

/-! Visible -/
namespace Tempo.Joint
open Finset R67
variable {I : Type} {m : I → Scale} {x : I → Word}

theorem Ready.peak {S : I → Finset ℚ} (h : Ready m x S) :
    Ready m x (fun i => if ht : (S i).Nonempty then (S i).max' ht else 0) :=
  ((h.serial.least (f:=fun _ v => 0-v)
    (fun ⦃_ _ _⦄ _ _ ha => (Ready.fixed _ _ 0).subRat ha)).fromOption
      (Ready.fixed _ _ 0)).change fun _ => maxFirst _

theorem Ready.ratLt {a b : I → ℚ} (h : Ready m x a) (g : Ready m x b) :
    Judge m x (fun i => a i<b i) := (g.ratLe h).neg.iff fun _ => not_le

theorem Ready.ratMin {a b : I → ℚ} (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => min (a i) (b i)) :=
  ((h.ratLe g).ite h g).change fun _ => (min_def ..).symm

theorem Judge.imp {p q : I → Prop} (h : Judge m x p) (g : Judge m x q) :
    Judge m x (fun i => p i → q i) := (h.neg.or g).iff fun _ => by tauto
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
namespace Public
open R67.Net
variable {u v : ∀ i,Mask (D i)}
omit [(i : I) → DecidableEq (D i)] in
theorem death (hh : Public m x g P h) (hd : Ready m x d) :
    Ready m x (fun i => (g i).death (P i) (h i) (d i)) :=
  let hv := hh.graph.ask.atValue hd
  hh.waited hv.proj1 hv.proj2
omit [(i : I) → DecidableEq (V i)] in
theorem words (hh : Public m x g P h) (hu : Ready m x u) :
    Ready m x (fun i => activeD (u i)) :=
  hh.graph.names.keep (fun i d => u i d ≠ 0) fun r _ hd _ =>
    ((hh.graph.names.via r).readTable (hu.via r) hd).ne (Ready.fixed _ _ 0)

theorem last (hh : Public m x g P h) (hu : Ready m x u) :
    Ready m x (fun i => (g i).lastVisit (P i) (h i) (u i)) :=
  ((hh.words hu).image (fun i => (g i).death (P i) (h i))
    fun r _ hd _ => (hh.via r).death hd).peak

theorem fraction (hh : Public m x g P h) (hu : Ready m x u) :
    Ready m x (fun i => (g i).x (P i) (h i) (u i)) :=
  (hh.exposure hu).div (hh.last hu)

theorem shown (hh : Public m x g P h) (n : ℕ) :
    Ready m x (fun i => Badge.displayed (g i) (P i) (h i) n) :=
  hh.labels.keep (fun i v => Tickets.frac n ≤ (g i).x (P i) (h i) v)
    fun r _ hv _ => (Ready.fixed _ _ _).ratLe ((hh.via r).fraction hv)
omit [(i : I) → DecidableEq (V i)] in
theorem part (hh : Public m x g P h) (hu : Ready m x u) (hv : Ready m x v) :
    Judge m x (fun i => Badge.part (u i) (v i)) := by
  have ht := hh.graph.names.forAll (fun i d => u i d ≠ 0 → v i d ≠ 0) (by
    intro J j y r d hd _
    have hz := hh.graph.names.via r
    exact ((hz.readTable (hu.via r) hd).ne (Ready.fixed _ _ 0)).imp
      ((hz.readTable (hv.via r) hd).ne (Ready.fixed _ _ 0)))
  exact ht.iff fun _ => by simp [Badge.part]

theorem lower (hh : Public m x g P h) (n : ℕ) (hu : Ready m x u) :
    Ready m x (fun i => Badge.lower (g i) (P i) (h i) n (u i)) :=
  (hh.shown n).keep _ fun r _ hv _ => (hh.via r).part hv (hu.via r)

theorem rights (hh : Public m x g P h) (n : ℕ) (hu : Ready m x u) :
    Ready m x (fun i => Badge.wanted (g i) (P i) (h i) n (u i)) :=
  let hl := hh.lower n hu
  (((hh.fraction hu).ratLe (Ready.fixed _ _ 1)).and
    (hl.card.natLe (Ready.fixed _ _ (Badge.cap n)))).ite (hu.insert hl) hu.singleton

theorem copies (hh : Public m x g P h) (d n : ℕ) :
    Ready m x (fun i => Tickets.replicas (Badge.displayed (g i) (P i) (h i) n)
      (Badge.wanted (g i) (P i) (h i) d)) :=
  (hh.shown n).biUnion _ fun r _ hu _ =>
    ((hh.via r).rights d hu).image _ (fun t _ hv _ => (hu.via t).zip hv)
end Public
end Tempo.Joint
