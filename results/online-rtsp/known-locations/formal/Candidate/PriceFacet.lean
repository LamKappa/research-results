import Candidate.ChartTest
namespace OnlineRTSP.Enclose
open Listing Deterministic

structure Facet where
  price : Int
  k : Int
  b : Int
  c : Int
  parts : List (Int × Int)
  deriving DecidableEq, Repr

def decode (q : Int × Int) := (read q.1, read q.2)
def Facet.model (q : Facet) : Model :=
  ⟨read q.price, ⟨read q.k,read q.b,read q.c⟩,q.parts.map decode⟩

def facet : Nat → Facet
  | 0 => ⟨399769600000,520014364672,2624159744,74153984,
    [(45875200000,36953948160),(68812800000,34371239936),(88473600000,83357335552),(106496000000,50167283712),(131072000000,-225852260352)]⟩
  | 1 => ⟨445644800000,532293976064,1967063040,80805888,
    [(45875200000,4433543168),(68812800000,57850036224),(88473600000,89060343808),(106496000000,105465872384),(131072000000,765799596032)]⟩
  | 2 => ⟨484966400000,423055884288,7574355968,2508554240,
    [(45875200000,344808128512),(68812800000,-178915803136),(88473600000,-34707275776),(106496000000,398820179968),(131072000000,1096616476672)]⟩
  | 3 => ⟨527564800000,558137638912,1860960256,75333632,
    [(45875200000,36402888704),(68812800000,-28939714560),(88473600000,148921679872),(106496000000,-109008191488),(131072000000,1251225665536)]⟩
  | 4 => ⟨579993600000,634361511936,-12510789632,1201471488,
    [(45875200000,-17232527360),(68812800000,-51818659840),(88473600000,153419939840),(106496000000,-64390103040),(131072000000,540972810240)]⟩
  | 5 => ⟨0,541750558720,908394496,112754688,
    [(45875200000,9208201216),(68812800000,50006589440),(88473600000,20816429056),(106496000000,146995380224),(131072000000,1298530271232)]⟩
  | _ => ⟨655360000000,655360000000,0,0,[]⟩

def c1 : Int := 152843812864
def c2 : Int := 1674772480

def agrees (f g : Model) :=
  decide (f.price=g.price ∧ f.base.k=g.base.k ∧ f.base.b=g.base.b ∧
     f.base.c=g.base.c ∧ f.pieces=g.pieces)

theorem agree_eq {f g : Model} (a : agrees f g=true) : f=g := by
  rcases f with ⟨_,⟨_,_,_⟩,_⟩;rcases g with ⟨_,⟨_,_,_⟩,_⟩
  have t := of_decide_eq_true a;dsimp only at t;grind

theorem fit (i : Nat) : (facet i).model=row i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact agree_eq (by decide +kernel)
  | _+6 => apply agree_eq;rw [facet,row] <;> first | omega | decide +kernel

theorem fit1 : read c1=s1 := by decide +kernel
theorem fit2 : read c2=s2 := by decide +kernel

end OnlineRTSP.Enclose
