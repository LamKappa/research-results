import Candidate.Offline2087.Close
import Candidate.Optimum

/-! A finite two-coordinate separation step. If a family has no
strictly positive separating price, keeping a nonpositive first
coordinate is possible after interpolating just two original rows. -/
namespace Offline2087.Dominance
open OnlineRTSP
variable {A : Type} {l : List A} {b c : A → Rat}

theorem small_extra (l : List A) (b c : A → Rat) (t : Rat)
    (h : ∀ v∈l, b v<0 → 0<c v+t*b v) :
    ∃ u : Rat, t<u ∧ ∀ v∈l, b v<0 → 0<c v+u*b v := by
  induction l with
  | nil => exact ⟨t+1,by grind,by simp⟩
  | cons a l ih =>
    obtain ⟨u,p,q⟩ := ih (fun v m => h v (.tail _ m))
    by_cases d : b a<0
    · have z := h a (.head _) d
      have n : 0< -b a := by grind
      let x := c a/(-b a)
      have e : x*(-b a)=c a := Rat.div_mul_cancel (Rat.ne_of_gt n)
      have k : t<x := (Rat.mul_lt_mul_right n).mp (by rw [e];grind)
      let y := min u ((t+x)/2)
      have v : t<y ∧ y<x ∧ y≤u := by unfold y;grind
      refine ⟨y,v.1,?_⟩
      intro w m g
      rcases List.mem_cons.mp m with rfl|m
      · have := Rat.mul_lt_mul_of_pos_right v.2.1 n;grind
      · have fee := q _ m g
        have := Rat.mul_le_mul_of_nonneg_right v.2.2 (show 0≤ -b w by grind)
        grind
    · exact ⟨u,p,fun w m k => q _ ((List.mem_cons.mp m).resolve_left (by intro e;rw [e] at k;contradiction)) k⟩

def slope (b c : A → Rat) (x : A) := -(c x)/b x

set_option maxHeartbeats 500000 in
theorem price (h : ∀ t : Rat, 0≤t → ∃ x∈l, c x+t*b x≤0) :
    (∃ x∈l, b x≤0 ∧ c x≤0) ∨
    (∃ x∈l, ∃ y∈l, 0<b x ∧ b y<0 ∧ b x*c y-b y*c x≤0) := by
  by_cases k : ∃ x∈l, b x≤0 ∧ c x≤0
  · exact .inl k
  obtain ⟨u,m,p⟩ := h 0 Rat.le_refl
  have q (x) (t : x∈l) (e : c x≤0) : 0<b x := by
    have := fun r => k ⟨x,t,r,e⟩;grind
  have cu : c u≤0 := by grind
  have bu := q _ m cu
  let z := l.filter (fun v => decide (0<b v))
  let x := cheapest (fun v => -(slope b c v)) u z
  have mem : u∈z := List.mem_filter.mpr ⟨m,decide_eq_true bu⟩
  have a : x∈z := by
    have w : x∈u::z := cheapest_mem ..
    exact (List.mem_cons.mp w).elim (fun e => by rw [e];exact mem) id
  have use : x∈l := (List.mem_filter.mp a).1
  have bx : 0<b x := of_decide_eq_true (List.mem_filter.mp a).2
  let t := slope b c x
  have paid : t*b x= -c x := Rat.div_mul_cancel (Rat.ne_of_gt bx)
  have positive (v) (m : v∈l) (w : 0<b v) : 0≤c v+t*b v := by
    have test : -t≤ -slope b c v := cheapest_le (fun a => -(slope b c a)) u z
      (.tail _ (List.mem_filter.mpr ⟨m,decide_eq_true w⟩))
    have smaller := Rat.mul_le_mul_of_nonneg_right (show slope b c v≤t by grind) (Rat.le_of_lt w)
    have eq : slope b c v*b v= -c v := Rat.div_mul_cancel (Rat.ne_of_gt w)
    grind
  have nz : 0≤t := by
    have y := positive _ m bu
    exact Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul];grind) bu
  have someNeg : ∃ y ∈ l, b y<0 ∧ c y+t*b y≤0 := by
    apply Classical.byContradiction;intro none
    obtain ⟨s,d,z⟩ := small_extra l b c t (fun v n h => by
      have := fun u => none ⟨v,n,h,u⟩;grind)
    obtain ⟨y,j,r⟩ := h s (by grind)
    have g : 0<b y := by
      by_cases n : b y<0
      · have := z _ j n;grind
      by_cases n' : b y=0
      · rw [n',Rat.mul_zero,Rat.add_zero] at r
        exact q _ j r
      grind
    have := positive _ j g
    have := Rat.mul_lt_mul_of_pos_right d g
    grind
  obtain ⟨y,n,by₀,j⟩ := someNeg
  have z₀ := Rat.mul_le_mul_of_nonneg_left j (Rat.le_of_lt bx)
  have eq := congrArg (fun v => v*b y) paid
  exact .inr ⟨x,use,y,n,bx,by₀,by grind⟩

end Offline2087.Dominance
