import RP.SF167.TimeSupplyGraph
import RP.SF167.WalkDecision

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
end Tempo
