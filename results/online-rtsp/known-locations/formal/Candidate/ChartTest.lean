import Candidate.DriftRows
import Candidate.PriceMenu
namespace OnlineRTSP.Enclose
open Listing

structure Chart where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  deriving DecidableEq, Repr

def million (k : Int) := const (fixed k 1000000)
def zero := const (pt 0)
def one := const (pt quantum)
def twice := const (pt (quantum*2))
def half := const (pt (quantum/2))
def Tile.adj (t : Tile) (n i j : Int) :=
  ((million n).add ((t.P.sub (const t.P.mid)).mul (million i))).add
    ((t.X.sub (const t.X.mid)).mul (million j))
def Tile.edges (t : Tile) : List Line :=
  [⟨zero,one.neg,zero⟩,⟨one.neg,one,zero⟩,⟨zero,zero,one.neg⟩,⟨t.P.neg,zero,one⟩]
def Chart.check (z : Chart) (t : Tile) (m : List Line) :=
  let W := t.adj z.a z.c z.d
  let H := t.adj z.b z.e z.f
  let F := fun a b => reject ((m++t.edges).map (t.move W H a b))
  F false false && F true false && F false true && F true true

variable {p X w h u v a b c x y : Rat} {t : Tile} {l : Line} {m : List Line}
variable {f g : Bool} {r s : Jet} {d : Band}

theorem jac (z : Band) (u v : Rat) (k : z.good a) :
    Estimate u v (const z) a a := const_ok k u v

theorem jz (p X : Rat) : Estimate p X zero 0 0 := const_ok zero_ok p X
theorem j1 (p X : Rat) : Estimate p X one 1 1 := const_ok one_ok p X
theorem j2 (p X : Rat) : Estimate p X twice 2 2 := const_ok (by unfold Band.good;decide +kernel) p X
theorem jhalf (p X : Rat) : Estimate p X half (1/2) (1/2) := const_ok (by unfold Band.good;decide +kernel) p X

theorem fit_adj (k : Within t p X) (n i j : Int) :
    ∃ q, Marks t p X (t.adj n i j) q := by
  let u := t.deltaP p
  let v := t.deltaX X
  have coef (l : Int) := const_ok
    (fixed_exact (d0:=1000000) (by decide +kernel) l (by decide +kernel)) u v
  have a := Estimate.sub k.P (const_ok (pt_ok t.x.center) u v)
  have b := Estimate.sub k.xVal (const_ok (pt_ok t.y.center) u v)
  exact ⟨_,_,((coef n).add (a.mul (coef i))).add (b.mul (coef j))⟩

theorem side_bounds (r : Situation p h X w) (b : h ≤ p) (k : Within t p X) :
    ∀ l ∈ t.edges, Fails t p X w h l := by
  have z : Marks t p X zero 0 := ⟨_,jz _ _⟩
  have a : Marks t p X one 1 := ⟨_,j1 _ _⟩
  have d : Marks t p X one.neg (-1) := ⟨_,(j1 _ _).neg⟩
  have q := r.early;have u := r.price;have v := r.high
  intro l m
  simp only [Tile.edges,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,z,d,z,by grind⟩
  · exact ⟨_,_,_,d,a,z,by grind⟩
  · exact ⟨_,_,_,z,z,d,by grind⟩
  · exact ⟨_,_,_,⟨_,Estimate.neg k.P⟩,z,a,by grind⟩

theorem Chart.separates {z : Chart} (r : Situation p h X w) (b : h ≤ p) (k : Within t p X)
    (hit : z.check t m=true) (fail : ∀ l ∈ m, Fails t p X w h l) : False := by
  obtain ⟨x,i⟩ := fit_adj k z.a z.c z.d
  obtain ⟨y,j⟩ := fit_adj k z.b z.e z.f
  obtain ⟨f,u,e⟩ := chooseSign (w-x)
  obtain ⟨g,v,d⟩ := chooseSign (h-y)
  apply drift_excluded (m:=m++t.edges) k i j e d
  · intro l mem
    exact (List.mem_append.mp mem).elim (fail l) (side_bounds r b k l)
  · simp only [check,Bool.and_eq_true] at hit
    cases f <;> cases g
    · exact hit.1.1.1
    · exact hit.1.2
    · exact hit.1.1.2
    · exact hit.2

end OnlineRTSP.Enclose
