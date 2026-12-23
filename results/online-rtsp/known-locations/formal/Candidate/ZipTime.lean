import Candidate.FrameMachine
import Candidate.FinalClock
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic 
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}


theorem zip_more {A B : Type} (l : List A) (r : List B) (x : A) :
    (l++[x]).zip r=l.zip r++r[l.length]?.toList.map (fun b => (x,b)) := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons a l ih =>
    cases r with
    | nil => simp
    | cons b r => simp only [List.cons_append,List.zip_cons_cons,ih,
        List.length_cons,List.getElem?_cons_succ]

theorem zip_width {A B : Type} [Codec A] [Codec B] (l : List A) (r : List B) :
    width (l.zip r)≤width l+width r := by
  induction l generalizing r with
  | nil => simp [width_nil]
  | cons a l ih =>
    cases r with
    | nil => simp [width_nil]
    | cons b r =>
      rw [List.zip_cons_cons,width_cons,width_pair,width_cons,width_cons]
      have := ih r;omega

theorem Calc.zip {A B : I → Type} [∀ i, Codec (A i)] [∀ i, Codec (B i)]
    {l : ∀ i, List (A i)} {r : ∀ i, List (B i)}
    (x : Calc N s l) (y : Calc N s r) :
    Calc N s (fun i => (l i).zip (r i)) := by
  let f := fun i (p : List (A i)) => (p,p.zip (r i))
  have size : Bounded (fun j : Visit l => N j.i) (fun j => width (f j.i j.prev)) := by
    refine (((x.bound.plus (x.bound.plus y.bound)).plus (Bounded.const N 1)).reindex Visit.i).le ?_
    intro j
    have m := width_append j.prev (j.a::j.rest)
    have u := width_length (j.a::j.rest)
    have v := zip_width j.prev (r j.i)
    rw [←j.eq] at m
    dsimp only [f]
    rw [width_pair];omega
  have init : Calc N s (fun i => f i []) := PT.const x.input (.node .tip .tip)
  suffices t : Calc N s (fun i => f i (l i)) from t.snd
  apply x.scan f init size
  intro z a prev ctx
  have bs := ((y.pull Visit.i ctx).index prev.fst.length).optionList
  have v := bs.map (fun j b => (j.a,b)) (fun x t => (a.pull Visit.i t).pair x)
  exact ((prev.fst.append a.singleton).pair (prev.snd.append v)).same
    (fun j => by dsimp only [f];rw [zip_more])

end OnlineRTSP.Bit

