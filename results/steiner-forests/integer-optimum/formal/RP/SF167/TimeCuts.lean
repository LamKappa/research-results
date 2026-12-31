import RP.SF167.TimeExplore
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
end Tempo
