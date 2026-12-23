import Candidate.HeadMarket
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}

def lowTest := Listing.safe
  (diff (atPoint (row 0) 0) (Listing.basic (9/4))) 0 (1/40)

def wedge : List (Rat×Rat) := [(1/40,14/100),(14/100,21/100),(21/100,27/100),(27/100,7/25)]

def wedgeTest (e : Rat×Rat) :=
  let amount := 13/20*(s1+s2*(13/20))
  Listing.clear e.1 e.2 (row 0).pieces &&
  Listing.clear e.1 e.2 (row 5).pieces &&
  Listing.safe (diff (diff (atPoint (row 0) e.1) (atPoint (row 5) e.1))
    (Listing.basic (1/4-amount))) e.1 e.2

theorem lowTest_ok : lowTest=true := by decide +kernel
theorem large_wedge : wedge.all wedgeTest=true := by decide +kernel

theorem low_price (v : 0≤p) (lim : p≤1/40) : 2*sq p≤loss 0 p 0-1/4*sq p := by
  have b := safe_all (f:=diff (atPoint (row 0) 0) (Listing.basic (9/4))) lowTest_ok v lim
  have c : Listing.clear 0 (1/40) (row 0).pieces=true := by decide +kernel
  rw [diff_eq,basic_eq,←atPoint_eq c v lim] at b
  rw [loss,ite_eq_right (by decide : (0:Nat)≠5)];grind

theorem fifth_test (v : 1/40≤p) (lim : p≤7/25) :
    loss 5 p (13/20)≤loss 0 p 0-1/4*sq p := by
  have cut : ∃ a∈wedge,a.1≤p ∧ p≤a.2 := by
    by_cases u : p≤14/100
    · exact ⟨(1/40,14/100),.head _,v,u⟩
    by_cases j : p≤21/100
    · exact ⟨(14/100,21/100),.tail _ (.head _),show 14/100≤p by grind,j⟩
    by_cases q : p≤27/100
    · exact ⟨(21/100,27/100),.tail _ (.tail _ (.head _)),show 21/100≤p by grind,q⟩
    · exact ⟨(27/100,7/25),.tail _ (.tail _ (.tail _ (.head _))),show 27/100≤p by grind,lim⟩
  obtain ⟨a,m,l,r⟩ := cut
  have t := List.all_eq_true.mp large_wedge a m
  simp only [wedgeTest,Bool.and_eq_true] at t
  have e := safe_all t.2 l r
  rw [diff_eq,diff_eq,basic_eq,←atPoint_eq t.1.1 l r,←atPoint_eq t.1.2 l r] at e
  rw [loss,ite_eq_left rfl,loss,ite_eq_right (by decide : (0:Nat)≠5)]
  grind

theorem fifth_drop (v : 13/20≤X) (p : Rat) :
    loss 5 p X≤loss 5 p (13/20) := by
  have ⟨a,b,_⟩ := Listing.surcharge
  have j := Rat.mul_le_mul_of_nonneg_left v b
  have c := Rat.mul_le_mul_of_nonneg_right v (show 0≤s1+s2*X by grind)
  have u := Rat.mul_le_mul_of_nonneg_right
    (show 13/20*(s1+s2*(13/20))≤X*(s1+s2*X) by grind) (sq_nn p)
  simp only [loss,ite_true];grind

theorem small_start (u : X≤1/20) (p : Rat) : goal p X≤Listing.best p 0 X := by
  have e : discountFactor X=0 := by unfold discountFactor;grind
  apply Rat.le_trans _ (benchmark (i:=0) (by decide) p 0 X)
  simp only [goal,guarantee,loss,e,Rat.zero_mul,Rat.mul_zero];grind

theorem large_start (u : 13/20≤X) (v : 0≤p) (lim : p≤7/25) :
    goal p X≤if p≤1/40 then guarantee 6 p 0 X else Listing.best p 0 X := by
  have top : discountFactor X≤1/4 := by unfold discountFactor;grind
  have z := Rat.mul_le_mul_of_nonneg_right top (sq_nn p)
  split
  · rename_i h
    have k := low_price v h
    rw [curve_six,goal];unfold sq at *;grind
  · rename_i h
    have k := Rat.le_trans (fifth_drop u p) (fifth_test (by grind) lim)
    apply Rat.le_trans _ (benchmark (i:=5) (by decide) p 0 X)
    rw [goal,guarantee,Rat.mul_zero];grind

end OnlineRTSP.HeadRule

