import Candidate.LeadingGroup
namespace OnlineRTSP.Bernstein

variable {x y u v p q a b c : Rat} {m n i j k : Nat} {r s t : Term}
variable {l z : List Term} {f g : Pack} {e : Int}


def signs : Nat → Int → Bool
  | 0,_ => true
  | n+1,t => decide (2*(t%place)<place) && signs n (t/place)

def good (p : Pack) := decide (2*p.size<place) && signs 25 p.code

theorem strip {a b c : Int} (m : 0<c) (low : -c < 2*a) (high : 2*a < c)
    (seen : 2*((a+c*b)%c)<c) :
    0 ≤ a ∧ (a+c*b)/c=b := by
  rw [Int.add_mul_emod_self_left] at seen
  have r : 0 ≤ a := by
    by_cases e : 0≤a
    · exact e
    · have w := Int.add_mul_emod_self_left a c 1
      rw [Int.mul_one,Int.emod_eq_of_lt (by omega) (by omega)] at w
      omega
  rw [Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt r (by omega),Int.zero_add]
  exact ⟨r,rfl⟩

theorem all_terms (x0 : 0≤x) (x1 : x≤1) (y0 : 0≤y) (y1 : y≤1)
    (h : InRange k l) (sm : k≤4)
    (range : ∀ t∈l, i ≤ t.key ∧ t.key<i+n) (small : 2*whole l size < place)
    (check : signs n (shifted l i)=true) :
    0 ≤ sumOn l (amount k x y) := by
  induction n generalizing l i with
  | zero =>
    have e : l=[] := by
      cases l with
      | nil => rfl
      | cons t z => have := range t (.head _);omega
    rw [e];exact Rat.le_refl
  | succ n ih =>
    rw [signs,Bool.and_eq_true,code_split l i (fun t w => (range t w).1)] at check
    have bound := size_split l i
    have := size_nonneg (low l i);have := size_nonneg (high l i)
    have val := abs_upper (low l i)
    have j := strip (by decide +kernel : 0<place)
      (a:=whole (low l i) Term.c) (by omega) (by omega) (of_decide_eq_true check.1)
    have tail := check.2
    rw [j.2] at tail
    have ok := ih (l:=high l i) (i:=i+1) (fun _ w => h _ (List.mem_filter.mp w).1)
      (by
        intro t w
        have ⟨u,v⟩ := List.mem_filter.mp w
        have t0 := range t u
        have := of_decide_eq_true v;omega) (by omega) tail
    have first : 0 ≤ sumOn (low l i) (amount k x y) := by
      rw [grouped (l:=low l i) (fun _ w => h _ (List.mem_filter.mp w).1) sm
        (i:=i) (fun _ w => of_decide_eq_true (List.mem_filter.mp w).2)]
      have lo := Rat.intCast_le_intCast.mpr j.1
      rw [Rat.intCast_zero] at lo
      exact Rat.mul_nonneg lo (weight_nonnegative x0 x1 y0 y1 ..)
    rw [←value_split l i]
    grind

structure UnitBox (x y : Rat) : Prop where
  left : 0≤x
  right : x≤1
  bottom : 0≤y
  top : y≤1

theorem Expansion.positive (a : Expansion x y k f p) (b : UnitBox x y)
    (step : k≤4) (test : good f=true) : 0≤p := by
  obtain ⟨l,valid,r,s,h⟩ := a
  have ⟨u,v⟩ := Bool.and_eq_true_iff.mp test
  have small : 2*whole l size < place := by have := of_decide_eq_true u;omega
  rw [←r] at v
  rw [←h]
  exact all_terms b.left b.right b.bottom b.top valid step
    (by intro t m;have := valid t m;unfold Term.valid at this;unfold Term.key;omega) small v

end OnlineRTSP.Bernstein

