import RP.SF167.TimeDiscount
namespace Tempo.Wood
open R67 R67.Net R67.ForestDP Finset Function
variable {V E D : Type} [DecidableEq V] [DecidableEq E] {g : Net V E D}
    {ns : List (Leaf V E)} {w : Leaf V E} {vs : List V} {es : List E}
    {a : ForestDP.Input V E ℚ} {f : Unary V ℚ} {n : ℕ} {d : Chart} {m : Scale}


def keepEdge (ends : E → V × V) (vs : List V) (i : E) (l : List E) :=
  if seen ends vs l (ends i).1 (ends i).2 then l else i::l

omit [DecidableEq E] in
theorem admits (ends : E → V × V) (vs : List V) (l : List E) :
    l.foldr (keepEdge ends vs) []=keepForest ends vs l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons,ih,keepForest];rfl

omit [DecidableEq E] in
theorem subforest (ends : E → V × V) (vs : List V) (l : List E) :
    List.Sublist (l.foldr (keepEdge ends vs) []) l := by
  induction l with
  | nil => exact .slnil
  | cons i l ih =>
    rw [List.foldr_cons,keepEdge]
    split
    · exact ih.cons _
    exact ih.cons_cons _

def nextLeaf (ends : E → V × V) (es : List E) :=
  (orientations ends es).find? (terminal ends es)
def remaining (ends : E → V × V) (es : List E) := match nextLeaf ends es with
  | none => es
  | some w => removeAll es w.edge

theorem fewer (ends : E → V × V) (es : List E) :
    List.Sublist (remaining ends es) es := by
  rw [remaining];split
  · exact List.Sublist.refl _
  exact List.filter_sublist

theorem leaf_sequence (ends : E → V × V) (n : ℕ) (es : List E) :
    (trail (remaining ends) n es).flatMap (fun s => (nextLeaf ends s).toList) =
      ForestDP.schedule ends n es := by
  induction n generalizing es with
  | zero => rfl
  | succ n ih =>
    rw [trail,List.flatMap_cons,ih,remaining]
    cases he : nextLeaf ends es with
    | some w =>
      unfold nextLeaf at he
      rw [ForestDP.schedule,he];rfl
    | none =>
      suffices h : ForestDP.schedule ends n es=[] by
        unfold nextLeaf at he
        rw [ForestDP.schedule,he]; exact h
      cases n with
      | zero => rfl
      | succ k =>
        unfold nextLeaf at he
        rw [ForestDP.schedule,he]
end Tempo.Wood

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


instance leafCode {V E : Type} [QCode V] [QCode E] : QCode (Leaf V E) where
  word w := word (w.x,w.y,w.edge)
  sep := by
    intro u v h
    have e := QCode.sep h
    cases u;cases v;simp_all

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
end Tempo
