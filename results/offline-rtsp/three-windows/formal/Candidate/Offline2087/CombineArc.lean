import Candidate.Offline2087.ExtensionAPI
import Candidate.Offline2087.StaticCost
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network Price
variable {V : Type}

def rev (e : Edge V) : Edge V := (e.2,e.1)
def symmetric (z : Split.Cap V) := ∀ e, z (rev e)=z e
theorem swap (vs : List V) (f : Edge V → Rat) :
    sumOn (Network.complete vs) (fun e => f (rev e))=sumOn (Network.complete vs) f := by
  have rewrite (g : Edge V → Rat) : sumOn (Network.complete vs) g =
      sumOn vs (fun x => sumOn vs (fun y => g (x,y))) := by
    rw [Network.complete,sum_flat]
    exact sumOn_congr _ (fun _ _ => sum_map ..)
  rw [rewrite,rewrite]
  exact commute vs vs (fun x y => f (y,x))

theorem balanced {z : Split.Cap V} (h : symmetric z) (vs : List V) : Split.balanced vs z := by
  intro S
  rw [Split.cut,Split.cut,←swap vs (fun e => Split.emit (Split.flip S) e (z e))]
  apply sumOn_congr;intro e _
  rw [h]
  simp only [Split.emit,Split.exits,Split.flip,rev,Bool.not_not,Bool.and_comm];rfl

variable [DecidableEq V]

def forward (vs : List V) (e : Edge V) := decide (vs.idxOf e.1 ≤ vs.idxOf e.2)
def collapse (vs : List V) (X : Split.Cap V) (e : Edge V) :=
  if e.1=e.2 then 0 else if forward vs e then X e+X (rev e) else 0
def bridge (ports : List V) (e : Edge V) : Rat :=
  if e.1 ∈ ports ∧ e.2 ∈ ports then 1 else 0
def load (ports : List V) (X : Split.Cap V) (e : Edge V) :=
  (X e+X (rev e))/2+bridge ports e

variable {vs : List V}
theorem flipped (all : ∀ v, v ∈ vs) (e : Edge V) (d : e.1≠e.2) :
    forward vs (rev e)= !(forward vs e) := by
  have ne : vs.idxOf e.1≠vs.idxOf e.2 := by
    intro h
    have get (x : V) : vs[vs.idxOf x]?=some x := by
      have a := List.idxOf_lt_length_of_mem (all x)
      rw [List.getElem?_eq_getElem a,List.getElem_idxOf a]
    have a := get e.1
    have b := get e.2
    rw [h,b] at a;exact d (Option.some.inj a.symm)
  unfold forward rev
  apply Bool.eq_iff_iff.mpr
  dsimp only
  simp only [decide_eq_true_eq]
  grind

theorem collapse_nn {X : Split.Cap V} (nn : ∀ e, 0 ≤ X e) (vs : List V) (e : Edge V) :
    0 ≤ collapse vs X e := by
  have := nn e;have := nn (rev e)
  unfold collapse;split <;> grind

theorem sum_collapse (all : ∀ v, v ∈ vs)
    (X f : Split.Cap V) (s : symmetric f) (zero : ∀ x, f (x,x)=0) :
    pay (Network.complete vs) (collapse vs X) f = pay (Network.complete vs) X f := by
  let charge := fun z : Split.Cap V => fun e => z e*f e
  have two (z : Split.Cap V) :
      sumOn (Network.complete vs) (fun e => charge z e+charge z (rev e)) =
        2*pay (Network.complete vs) z f := by
    rw [sumOn_add,swap vs (charge z)]
    change pay _ z f+pay _ z f=_
    grind
  have d (e : Edge V) :
      charge (collapse vs X) e+charge (collapse vs X) (rev e)=charge X e+charge X (rev e) := by
    unfold charge;rw [s]
    by_cases n : e.1=e.2
    · obtain ⟨x,y⟩ := e
      change x=y at n
      subst y;rw [zero];grind
    have a : (rev e).1 ≠ (rev e).2 := Ne.symm n
    rw [collapse,collapse,ite_eq_right n,ite_eq_right a,flipped all e n,
      show rev (rev e)=e by rfl]
    cases t : forward vs e <;> simp <;> grind
  have e := sumOn_congr (Network.complete vs) (fun e _ => d e)
  rw [two,two] at e;grind

theorem bridge_nn (ports : List V) (e : Edge V) : 0 ≤ bridge ports e := by
  unfold bridge;split <;> grind
theorem load_nn (ports : List V) (X : Split.Cap V) (n : ∀ e, 0≤X e) (e : Edge V) :
    0 ≤ load ports X e := by
  have := n e;have := n (rev e);have := bridge_nn ports e
  unfold load;grind

theorem load_symm (ports : List V) (X : Split.Cap V) :
    symmetric (load ports X) := by
  intro e
  rw [load,load,show rev (rev e)=e by rfl]
  have eq : bridge ports (rev e)=bridge ports e := by
    unfold bridge rev;dsimp only;grind
  rw [eq];grind

theorem unrooted (vs ports : List V) (X : Split.Cap V) (S : V → Bool) :
    boundary (Network.complete vs) X S ≤ 2*Split.cut vs (load ports X) S := by
  let f := fun e : Edge V => Quota.bit (Split.cross S e)
  have k : symmetric f := by intro e;unfold f Split.cross rev;dsimp only;rw [Bool.xor_comm]
  have a : pay (Network.complete vs) (fun e => X (rev e)) f = pay (Network.complete vs) X f := by
    have t := swap vs (fun e => X e*f e)
    apply Eq.trans _ t
    apply sumOn_congr;intro e _
    exact congrArg (X (rev e)*·) (k e).symm
  have b : boundary (Network.complete vs) X S = pay (Network.complete vs) X f := by
    apply sumOn_congr;intro e _
    unfold edgeCut f Quota.bit Split.cross;grind
  have z : Split.undirected vs (load ports X) S =
      pay (Network.complete vs) (load ports X) f := by
    apply sumOn_congr;intro e _
    unfold Split.across f Quota.bit;split <;> grind
  have s : Split.undirected vs (load ports X) S=2*Split.cut vs (load ports X) S := by
    rw [Split.mirror,←balanced (load_symm _ _)];grind
  have v : pay (Network.complete vs) X f + pay (Network.complete vs) (fun e => X (rev e)) f ≤
      2*pay (Network.complete vs) (load ports X) f := by
    unfold pay
    rw [←sumOn_add,←sum_left]
    apply sumOn_mono;intro e _
    have q : 0 ≤ f e := Quota.bit_nn _
    have := Rat.mul_nonneg (bridge_nn ports e) q
    unfold load;grind
  rw [a] at v
  rw [b,←s,z];grind

theorem boundary_collapse (all : ∀ v, v ∈ vs) (X : Split.Cap V) (S : V → Bool) :
    boundary (Network.complete vs) (collapse vs X) S=boundary (Network.complete vs) X S := by
  let f := fun e : Edge V => Quota.bit (Split.cross S e)
  have k : symmetric f := by intro e;unfold f Split.cross rev;dsimp only;rw [Bool.xor_comm]
  have b (x : Split.Cap V) : boundary (Network.complete vs) x S=pay (Network.complete vs) x f := by
    apply sumOn_congr;intro e _
    unfold edgeCut f Quota.bit Split.cross;grind
  rw [b,b]
  exact sum_collapse all X f k (fun x => by simp [f,Split.cross,Quota.bit])
end Offline2087.Channel
