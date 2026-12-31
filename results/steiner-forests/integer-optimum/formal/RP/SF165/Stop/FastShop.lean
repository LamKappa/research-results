import RP.SF165.Stop.Search
import RP.SF165.Stop.FastProbe

/-! The pin, the eligibility mask and the entire two-price family are
computed from the current public registers. -/

namespace R65.Stop.Fast
noncomputable section
open QCode Finset R67 R67.Net Tempo.Joint
open scoped Classical
variable {I J : Type} {m : I → Tempo.Scale} {x : I → Tempo.Word} {y : J → Tempo.Word} {j : J → I}
  {V E D : I → Type}
  [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
  [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
  [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)]
  {g : ∀ i,Net (V i) (E i) (D i)} {P N F : ∀ i,Finset (E i)}
  {S U L : ∀ i,Finset (V i)} {p q : ∀ i,V i → ℚ}
  {a b c : I → ℚ} {u v : ∀ i,V i}

structure Market (m : I → Tempo.Scale) (x : I → Tempo.Word)
    (s : ∀ i,Shop (V i)) : Prop where
  all : Ready m x (fun i => (univ:Finset (V i)))
  keys : Ready m x (fun i => (s i).keys)
  fresh : Ready m x (fun i => (s i).fresh)
  origin : Ready m x (fun i => (s i).origin)
  prize : Ready m x (fun i => (s i).prize)
  priority : Ready m x (fun i => (s i).priority)
  allow : Ready m x (fun i => (s i).allow)
  weight : Ready m x (fun i => (s i).weight)

namespace Market
variable {s : ∀ i,Shop (V i)} (h : Market m x s)
include h

omit [∀ i,DecidableEq (V i)] in
theorem via (r : Refines m x y j) :
    Market (m ∘ j) y (fun i => s (j i)) :=
  ⟨h.all.via r,h.keys.via r,h.fresh.via r,h.origin.via r,h.prize.via r,
    h.priority.via r,h.allow.via r,h.weight.via r⟩

omit [∀ i,DecidableEq (V i)] in
theorem fee (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => (s i).fee (a i) (b i)) :=
  (((Ready.fixed _ _ (1:ℚ)).subRat h.weight).mul ha).add (h.weight.mul hb)

theorem pin (hu : Ready m x u) (ha : Ready m x a) (hb : Ready m x b) :
    Judge m x (fun i => (s i).pinOK (u i) (a i) (b i)) :=
  ((Ready.fixed _ _ (0:ℚ)).ratLe hb).and ((hb.ratLe ha).and
    ((ha.eq hb).or (h.allow.flag.and ((hu.setMem h.origin).and
      ((h.all.readTable h.prize hu).ratLe hb)))))

theorem tags : Ready m x (fun i => (s i).tags) := by
  apply (h.origin.productSet (h.origin.productSet h.origin)).keep
  intro J j y r v hv _
  have hh := h.via r
  exact hh.pin hv.proj1 (hh.all.readTable hh.prize hv.proj2.proj1)
    (hh.all.readTable hh.prize hv.proj2.proj2)

theorem screen (hq : Ready m x q) (hu : Ready m x u) (ha : Ready m x a)
    (hb : Ready m x b) :
    Ready m x (fun i => (s i).screen (q i) (u i) (a i) (b i)) := by
  apply h.keys.keep
  intro J j y r v hv _
  have hh := h.via r
  have hp := hh.all.readTable hh.prize hv
  have hx := hh.all.readTable hh.priority hv
  have hy := hh.all.readTable hh.priority (hu.via r)
  exact ((hp.ratLe (ha.via r)).and (((hb.via r).ratLt hp).imp
    ((hv.setMem hh.fresh).and (hx.natLe hy)))).and
    (((Ready.fixed _ _ Cfg.h).mul hp).ratLe (hh.all.readTable (hq.via r) hv))

omit [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)] in
theorem sell (ha : Ready m x a) (hb : Ready m x b)
    {l : ∀ i,Leaf.Hit (V i) (E i)} (hl : Ready m x l) :
    Ready m x (fun i => (s i).sell (a i) (b i) (l i)) := by
  have hp := hl.proj2.proj2.highest (h.prize.function h.all)
  exact hl.proj1.flag.ite (hl.proj2.zip (ha.zip hb)) (hl.proj2.zip (hp.zip hp))

theorem select (hg : Given m x g) (hn : Ready m x N)
    (hq : Ready m x q) (k : ℕ) :
    Ready m x (fun i => (s i).select (g i) (N i) k (q i)) := by
  apply Ready.headOpt
  apply Ready.serial
  apply h.tags.biUnion
  intro J j y r v hv _
  have hh := h.via r
  have ha := hh.all.readTable hh.prize hv.proj2.proj1
  have hb := hh.all.readTable hh.prize hv.proj2.proj2
  have hu := hv.proj1
  have hs := hh.screen (hq.via r) hu ha hb
  have ht := search (hg.via r) (hn.via r) hs hh.prize (hq.via r) hu (hh.fee ha hb) k
  exact ht.image _ fun r' _ hy _ => (hh.via r').sell (ha.via r') (hb.via r') hy

end Market

end
end R65.Stop.Fast
