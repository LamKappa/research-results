import RP.SF167.TimeForestList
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
end Tempo
