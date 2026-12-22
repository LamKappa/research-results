import RP.SF167.TimeCuts
import RP.SF167.TimeChoose

namespace Tempo.Sweep
open QCode Finset R67 Function
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
 (g : Net V E D) (es : List E)


abbrev Line (E : Type) := Finset E × E × ℚ × ℚ
abbrev State (E : Type) := (Finset E × (E → ℚ)) × ℚ × List (Line E)
def initial (g : Net V E D) (P : Finset E) : State E :=
  ((P,g.cost),0,[])
def appendOne (z : State E) (e : E) : State E :=
  let t := g.timeTo z.1.1 z.1.2 e
  ((insert e z.1.1,g.updated z.1.1 z.1.2 t),z.2.1+t,
    z.2.2++[(z.1.1,e,z.2.1,t)])

def inc (z : State E) :=
  if g.serves z.1.1 then z else
    match g.chooseEdge es z.1.1 z.1.2 with
    | none => z
    | some e => appendOne g z e

def report : History E → Finset E → ℚ → List (Line E)
 | .done,_,_ => []
 | .tick e t h,P,u => (P,e,u,t)::report h (insert e P) (u+t)

theorem count (z : State E) (n : ℕ) :
    ((inc g es)^[n] z).2.2 =
    z.2.2 ++ report (g.growth es n z.1.1 z.1.2) z.1.1 z.2.1 := by
  induction n generalizing z with
  | zero => simp [Net.growth,report]
  | succ n ih =>
    rw [iterate_succ_apply,ih,Net.growth]
    by_cases hs : g.serves z.1.1
    · simp only [ite_eq_left hs,inc]
      cases n <;> simp [Net.growth,hs]
    simp only [ite_eq_right hs,inc]
    cases hc : g.chooseEdge es z.1.1 z.1.2 with
    | none =>
      cases n <;> simp [Net.growth,hs,hc]
    | some a =>
      simp [appendOne,report]

end Tempo.Sweep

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
end Tempo
