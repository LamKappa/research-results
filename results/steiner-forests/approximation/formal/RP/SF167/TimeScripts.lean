import RP.SF167.TimeWindow
namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}

namespace Given
theorem plans (hg : Given m x g) (hp : Ready m x P) (hq : Ready m x q) (hs : Ready m x S)
    (n : ℕ) : Ready m x (fun i => Net.Band.plans (g i) (P i) (q i) n (S i)) := by
  induction n generalizing I with
  | zero => exact (hs.zip (Ready.fixed m x (0:ℚ))).singleton
  | succ n ih =>
    simp only [Net.Band.plans]
    apply (hs.zip (Ready.fixed m x (0:ℚ))).insert
    apply (hg.points.universeProd hg.points).biUnion
    intro J j y r a ha _
    have hu := hg.via r
    have ht := hs.via r
    have hh := ha.proj1.setMem ht
    have hd := hu.walk (hp.via r) ha.proj1 ha.proj2
    have he := ih hu (hp.via r) (hq.via r) (ha.proj2.insert ht)
    have hv := (hq.via r).cell hu.points hu.points ha.proj1 ha.proj2
    exact (hh.and hd).ite (he.image _ (fun u _ hb _ =>
      hb.proj1.zip ((hv.via u).add hb.proj2))) (Ready.vac ..)

theorem scripts (hg : Given m x g) (hp : Ready m x P) (hq : Ready m x q) (hs : Ready m x S)
    (n : ℕ) : Ready m x (fun i => Desk.scripts (g i) (P i) (q i) n (S i)) := by
  induction n generalizing I with
  | zero => exact ((hs.zip (Ready.fixed m x (0:ℚ))).zip (Ready.nil ..)).singleton
  | succ n ih =>
    simp only [Desk.scripts]
    apply ((hs.zip (Ready.fixed m x (0:ℚ))).zip (Ready.nil m x (fun i => V i × V i))).insert
    apply (hg.points.universeProd hg.points).biUnion
    intro J j y r a ha _
    have hu := hg.via r
    have ht := hs.via r
    have hh := ha.proj1.setMem ht
    have hd := hu.can (hp.via r) ha.proj1 ha.proj2
    have he := ih hu (hp.via r) (hq.via r) (ha.proj2.insert ht)
    have hv := (hq.via r).cell hu.points hu.points ha.proj1 ha.proj2
    exact (hh.and hd).ite (he.image _ (fun u _ hb _ =>
      (hb.proj1.proj1.zip ((hv.via u).add hb.proj1.proj2)).zip ((ha.via u).cons hb.proj2)))
      (Ready.vac ..)

omit [(i : I) → DecidableEq (D i)] in
theorem joint (hg : Given m x g) (hq : Ready m x q) (hr : Ready m x r) :
    Ready m x (fun i => jointPrice (g i) (q i) (r i)) :=
  hg.points.square hg.points _ (fun j _ _ ha hb =>
    let h := hg.via j
    (h.direct ha hb).ratMin (((hq.via j).cell h.points h.points ha hb).add (hr.via j)))

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (T i)] in
theorem inputs (hg : Given m x g) (hf : CanCall m x f) (hi : Ready m x i₀) (w : R67.Width) :
    Ready m x (fun i => (g i).ask (f i (i₀ i) w)) :=
  hg.ask.atValue ((reserve m x).readTable (hf.atValue hi) (Ready.fixed _ _ w))

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (T i)] in
theorem witnessed (hg : Given m x g) (hf : CanCall m x f)
    (hb : Ready m x B) (hs : Ready m x S) :
    Judge m x (fun i => Parcel.witnessed (g i) (f i) (B i) (S i)) := by
  apply hb.forAll
  intro J j y r a ha _
  apply Judge.allFixed
  intro w
  have hp := (hg.via r).inputs (hf.via r) ha w
  exact (hp.proj1.setMem (hs.via r)).and (hp.proj2.setMem (hs.via r))

omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem admitPair (hg : Given m x g) (hf : CanCall m x f)
    (ht : Ready m x t) (ha : Ready m x a) (hb : Ready m x b) (hz : Ready m x B)
    {v : ∀ i,Finset (V i) × ℚ} (hv : Ready m x v) :
    Judge m x (fun i => Parcel.admissible (g i) (f i) (t i) (a i) (b i) (B i) (v i)) := by
  apply Judge.and (hb.setMem hv.proj1)
  apply Judge.and (hg.witnessed hf hz hv.proj1)
  apply Judge.and
  · apply hz.forAll
    intro J j y r u hu _
    have h := hg.via r
    have hd := (h.inputs (hf.via r) hu center).proj1
    exact ((h.direct (ha.via r) hd).ratLe (ht.via r)).and (h.walk h.edges (ha.via r) hd)
  apply hz.forAll
  intro J j y r u hu _
  have h := hg.via r
  have hd := (h.inputs (hf.via r) hu center).proj1
  exact ((h.direct hd (hb.via r)).ratLe (ht.via r)).and (h.walk h.edges hd (hb.via r))

end Given
end Tempo
