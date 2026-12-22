import RP.Tempo.Domain
import RP.SF167.Support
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


structure Given (m : Scale) (x : I → Word) (g : ∀ i,Net (V i) (E i) (D i)) : Prop where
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
    Given m y (fun i => g (j i)) :=
  ⟨h.points.via r,h.edges.via r,h.names.via r,h.ends.via r,h.ask.via r,h.cost.via r,
    fun _ => h.codeV _,fun _ => h.codeE _⟩

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem restrict (h : Given m x g) (p : I → Prop) :
    Given m (fun i : Subtype p => x i) (fun i => g i) :=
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
open R67.Input
def facts {n : ℕ} (e : Edge n) := ((e.left,e.right),(e.num,e.pred+1))

instance edgeCode (n : ℕ) : QCode (Edge n) where
  word e := word (facts e)
  sep := by
    intro e q he
    have h := QCode.sep he
    cases e
    cases q
    simp_all [facts]

def graphWord {n : ℕ} (a : Instance n) := word (n,(a.edges,a.needs))

variable {n : I → ℕ} {u : ∀ i,Instance (n i)} {H : ∀ i,List (Edge (n i))}
    {R : ∀ i,List (Fin (n i) × Fin (n i))} {b : ∀ i,Edge (n i)}

theorem read_edges (h : Ready m x H) :
    Ready m x (fun i => (H i).map Edge.left ++ (H i).map Edge.right) := by
  have h₀ : Ready m x (fun i => (H i).map Edge.left) := by
    apply h.map (fun _ => Edge.left)
    intro J j y r a ha _
    have ht : Ready m y (fun i => facts (a i)) := ha
    exact ht.proj1.proj1
  have h₁ : Ready m x (fun i => (H i).map Edge.right) := by
    apply h.map (fun _ => Edge.right)
    intro J j y r a ha _
    have ht : Ready m y (fun i => facts (a i)) := ha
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
    have hv : Ready m y (fun i => facts ((u (j i)).edges.get (e i))) := (h.via r).get he
    exact hv.proj1
  · intro J j y r d hd
    exact (k.via r).get hd
  intro J j y r e he
  have hv : Ready m y (fun i => facts ((u (j i)).edges.get (e i))) := (h.via r).get he
  exact hv.proj2.proj1.coe.div hv.proj2.proj2.coe

theorem from_word (m : Scale) (u : ∀ i,Instance (n i)) :
    Given m (fun i => graphWord (u i)) (fun i => (u i).core) := by
  have he := Ready.start m (fun i => (n i,((u i).edges,(u i).needs)))
  exact core he.proj2.proj1 he.proj2.proj2

end Source
end Tempo
