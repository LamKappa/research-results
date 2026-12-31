import RP.SF167.TimeLeafLedger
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
end Tempo
