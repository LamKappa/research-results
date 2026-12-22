import RP.SF167.TimeDeliver
import RP.SF167.ClearTable
namespace Tempo
open QCode
theorem search_eq {A B : Type} (f : A → Option B) (l : List A) :
    (l.flatMap (fun a => (f a).toList)).head?=l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.findSome?]
    cases f a with
    | some b => rfl
    | none => exact ih

theorem Ready.search {I : Type} {A B : I → Type}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)] {m : Scale} {x : I → Word}
    {l : ∀ i,List (A i)} (hl : Ready m x l) (f : ∀ i,A i → Option (B i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : ∀ t,A (j t),Ready m y a →
        (∀ i,a i ∈ l (j i)) → Ready m y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (l i).findSome? (f i)) :=
  (hl.concatMap (fun i a => (f i a).toList)
    (fun r a ha he => (body r a ha he).someList)).headOpt.change fun _ => search_eq ..
end Tempo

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
    (h.setSum _ fun t a ha _ => hp (r.comp t) a ha).ratLt (hc.via r)).serial.headOpt

end Given
end Tempo
