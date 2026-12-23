import Candidate.ChildCharge
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def halfOffset : Nat := 12800000000000000
def stub (x : Rat) := (floorD x+(halfOffset:Int)).toNat
def bounded (x : Rat) := decide (-(halfOffset:Int)≤floorD x ∧ floorD x≤(halfOffset:Int))

def stitch (x y : Rat) := ((floorD x+floorD y:Int):Rat)/scaleD

theorem stitch_exact (x y : Rat) : floorD (stitch x y)=floorD x+floorD y := by
  have q : scaleD≠0 := by decide +kernel
  rw [floorD,stitch,Rat.mul_comm,Rat.div_mul_cancel q,Rat.floor_intCast]

theorem mix_code {x y : Rat} (p : bounded x=true) (q : bounded y=true) :
    valid (stitch x y)=true ∧ ticket (stitch x y)=stub x+stub y := by
  unfold bounded at p q
  have a := of_decide_eq_true p
  have b := of_decide_eq_true q
  unfold valid ticket stub
  rw [stitch_exact]
  have e : (offset:Int)=2*halfOffset := by decide +kernel
  constructor
  · exact decide_eq_true (by omega)
  · omega

theorem change_cost {u a b : Int} (ub : u≤a) (hi : a≤u+1)
    (small : b≤(offset:Int)) :
    conservative b a≤conservative b u+((offset:Int)+1) := by
  have k : a=u ∨ a=u+1 := by omega
  rcases k with rfl|rfl
  · omega
  · simp only [conservative,Int.mul_add,Int.mul_one,magnitude];omega

theorem stitched_loss {q : Rat} (ok : valid q=true) (x y : Rat) :
    conservative (floorD q) (floorD (x+y))≤
      conservative (floorD q) (floorD (stitch x y))+((offset:Int)+1) := by
  rw [stitch_exact]
  exact change_cost (floor_pair x y).1 (floor_pair x y).2 (terms_ok ok).2

end OnlineRTSP.Deterministic.Columns

