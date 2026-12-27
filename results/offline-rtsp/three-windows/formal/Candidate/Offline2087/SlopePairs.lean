import Candidate.Offline2087.SlopeRun
import Candidate.Offline2087.OrbitCode
namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Stack OnlineRTSP.Bit

def duelAt {A : Type} (s a : Test A) (l : List (Test A)) (j : Nat) :=
  (cheapest Prod.snd a (l.take j)).2-((l[j]?).getD s).2

theorem mapped {A : Type} (s a : Test A) (l : List (Test A)) :
    (List.range l.length).map (duelAt s a l)=differences a l := by
  induction l generalizing a with
  | nil => rfl
  | cons y l ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,differences]
    have k : duelAt s a (y::l) ∘ Nat.succ=duelAt s (compareNext a y) l := by
      funext j
      simp only [Function.comp_apply,duelAt,List.take_succ_cons,List.getElem?_cons_succ,
        cheapest,compareNext]
    rw [k,ih];rfl

def pairAt (l r : List Rat) (j : Nat) := ((l[j]?).getD 0,(r[j]?).getD 0)
def bad (v : Rat×Rat) := bit v.1 != bit v.2
theorem first_eq (l r : List Rat) :
    ((List.range (min l.length r.length)).map (pairAt l r)).find? bad=first l r := by
  induction l generalizing r with
  | nil => simp [first]
  | cons a l ih =>
    cases r with
    | nil => simp [first]
    | cons b r =>
      rw [List.length_cons,List.length_cons,show min (l.length+1) (r.length+1)=
          min l.length r.length+1 by omega,List.range_succ_eq_map,List.map_cons,List.map_map]
      have k : pairAt (a::l) (b::r) ∘ Nat.succ=pairAt l r := by
        funext j;simp only [pairAt,Function.comp_apply,List.getElem?_cons_succ]
      rw [k,List.find?,ih,first]
      cases h : bit a <;> cases g : bit b <;> simp [pairAt,bad,h,g]

namespace Code
variable {I : Type} {n : I → Nat} {s : I → Expr} {A : I → Type}
    [ca : ∀ i, Codec (A i)] {x : ∀ i, Test (A i)} {l : ∀ i, List (Test (A i))}
    {a b : I → List Rat}

theorem record (u : Calc n s x) (v : Calc n s l) :
    Calc n s (fun i => differences (x i) (l i)) := by
  have y := v.asDisplay.num.range.calc
  apply Calc.same (a:=fun i => (List.range (l i).length).map (duelAt (x i) (x i) (l i)))
    _ (fun i => mapped ..)
  apply y.map
  intro z j c
  have h := v.pull Visit.i c
  have g := u.pull Visit.i c
  have t := (Offline2087.Program.take h j.use).cheapest g
    (c:=fun _ x => x.2) (fun ⦃_ _⦄ _ _ _ v => v.snd)
  exact (t.snd.use.ratSub ((h.index j.use).getD g).snd.use).calc

theorem tour (u : Calc n s l) : Calc n s (fun i => tournament (l i)) := by
  apply u.listCases (fun _ => tournament)
  · exact PT.const u.input .tip
  · intro J z k x vs _ ctx next rest
    exact record next rest

omit ca in
theorem pair_code (h : Ready n s a) (g : Ready n s b) :
    Ready n s (fun i => first (a i) (b i)) := by
  let d := fun i => min (a i).length (b i).length
  have u : Unary n s d := by
    have v := h.calc.asDisplay.num
    have w := g.calc.asDisplay.num
    exact ((v.value.le w.value).ite v.asList w.asList).same (fun i => by
      unfold d;by_cases p : (a i).length≤(b i).length
      · simp [p,Nat.min_eq_left p]
      · simp [p,Nat.min_eq_right (by omega : (b i).length≤(a i).length)])
  have z : Calc n s (fun i => (List.range (d i)).map (pairAt (a i) (b i))) := by
    apply u.range.calc.map
    intro y j w
    have l := h.calc.pull Visit.i w
    have r := g.calc.pull Visit.i w
    exact ((l.index j.use).getD (w.const (0:Rat)).calc).pair
      ((r.index j.use).getD (w.const (0:Rat)).calc)
  have r := z.find (fun _ => bad) (by
    intro y x ctx
    have z := ctx.const (0:Rat)
    exact ((z.ratLt x.fst.use).xor (z.ratLt x.snd.use)).same
      (fun i => by unfold bad bit;dsimp only))
  exact (r.same (fun i => first_eq ..)).use
end Code
end Offline2087.Parametric
