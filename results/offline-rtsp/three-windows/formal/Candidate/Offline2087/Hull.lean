import Candidate.Offline2087.StrictPrice
import Candidate.CutBound

namespace Offline2087.Dominance
open OnlineRTSP OnlineRTSP.Network
variable {E : Type}
abbrev Point (E : Type) := E → Rat
def mix (t : Rat) (v w : Point E) : Point E := fun i => t*v i+(1-t)*w i
inductive Hull (X : List (Point E)) : Point E → Prop where
  | single {v} (m : v ∈ X) : Hull X v
  | average {v w t} (a : Hull X v) (b : Hull X w) (k : 0≤t) (h : t≤1) :
      Hull X (mix t v w)

def blend (i : E) (v w : Point E) := mix ((-w i)/(v i-w i)) v w
def retained (i : E) (X : List (Point E)) :=
  (X.filter (fun v => decide (v i≤0))) ++
    (X.filter (fun v => decide (0<v i))).flatMap (fun v =>
      (X.filter (fun w => decide (w i<0))).map (blend i v))
def product (l : List E) (w v : Point E) := sumOn l (fun i => w i*v i)
def Possible (l : List E) (X : List (Point E)) :=
  ∀ w : Point E, (∀ i∈l, 0≤w i) → ∃ v∈X, product l w v≤0

variable {X Y : List (Point E)} {l : List E} {i : E} {u v w : Point E}

theorem linear (l : List E) (w v u : Point E) (t : Rat) :
    product l w (mix t v u) = t*product l w v+(1-t)*product l w u := by
  unfold product
  rw [←sum_left,←sum_left,←sumOn_add]
  apply sumOn_congr;intro x _
  unfold mix;grind

theorem expression {a b x y : Rat} (z : 0<a) (n : b<0) :
    let t := (-b)/(a-b)
    0≤t ∧ t≤1 ∧ t*a+(1-t)*b=0 ∧ (a*y-b*x≤0 → t*x+(1-t)*y≤0) := by
  let t := (-b)/(a-b)
  have p : 0<a-b := by grind
  have k : t*(a-b)= -b := Rat.div_mul_cancel (Rat.ne_of_gt p)
  refine ⟨Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul,k];grind) p,
    Rat.le_of_mul_le_mul_right (by rw [Rat.one_mul,k];grind) p,?_,?_⟩
  · change t*a+(1-t)*b=0;grind
  · intro q
    change t*x+(1-t)*y ≤ 0
    apply Rat.le_of_mul_le_mul_right _ p
    have K₁ := congrArg (fun z => z*x) k
    have K₂ := congrArg (fun z => z*y) k
    grind

theorem survivor (p : v ∈ retained i X) : v i≤0 ∧ Hull X v := by
  rcases List.mem_append.mp p with h|h
  · obtain ⟨k,a⟩ := List.mem_filter.mp h
    exact ⟨of_decide_eq_true a,.single k⟩
  obtain ⟨u,m,k⟩ := List.mem_flatMap.mp h
  obtain ⟨w,n,rfl⟩ := List.mem_map.mp k
  obtain ⟨c,p⟩ := List.mem_filter.mp m
  obtain ⟨d,q⟩ := List.mem_filter.mp n
  have t := expression (x:=0) (y:=0)
    (show 0<u i from of_decide_eq_true p) (show w i<0 from of_decide_eq_true q)
  exact ⟨show (blend i u w) i≤0 by unfold blend mix;rw [t.2.2.1];exact Rat.le_refl,.average (.single c) (.single d) t.1 t.2.1⟩

theorem Hull.under (q : Hull Y u) (b : ∀ x∈Y, x i≤0) : u i≤0 := by
  induction q with
  | single m => exact b _ m
  | @average x y t _ _ n k a c =>
    have := Rat.mul_le_mul_of_nonneg_left a n
    have := Rat.mul_le_mul_of_nonneg_left c (show 0≤1-t by grind)
    unfold mix;grind

theorem Hull.flat (q : Hull Y u) (b : ∀ x∈Y, Hull X x) : Hull X u := by
  induction q with
  | single m => exact b _ m
  | average _ _ n k a c => exact .average a c n k

theorem Possible.cut [DecidableEq E] (p : Possible (i::l) X) (d : i∉l) :
    Possible l (retained i X) := by
  intro w n
  have q (t : Rat) (m : 0≤t) : ∃ v∈X, product l w v+t*v i≤0 := by
    let y := fun j => if i=j then t else w j
    obtain ⟨v,k,u⟩ := p y (by
      intro x h
      unfold y
      split
      · exact m
      · next b => exact n x ((List.mem_cons.mp h).resolve_left (Ne.symm b)))
    have same : product l y v=product l w v := by
      apply sumOn_congr;intro j a
      simp only [y,ite_eq_right (show i≠j by intro h;subst j;contradiction)]
    change y i*v i+product l y v ≤ 0 at u
    rw [same,show y i=t from ite_eq_left rfl] at u
    exact ⟨_,k,by grind⟩
  rcases price (b:=fun x => x i) (c:=product l w) q with ⟨v,m,u,b⟩|⟨v,m,u,k,r,t,z⟩
  · exact ⟨v,List.mem_append_left _ (List.mem_filter.mpr ⟨m,decide_eq_true u⟩),b⟩
  · refine ⟨blend i v u,List.mem_append_right _
      (List.mem_flatMap.mpr ⟨v,List.mem_filter.mpr ⟨m,decide_eq_true r⟩,
      List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨k,decide_eq_true t⟩,rfl⟩⟩),?_⟩
    rw [blend,linear]
    exact (expression r t).2.2.2 z

theorem finite [DecidableEq E] (nd : l.Nodup) (h : Possible l X) :
    ∃ x, Hull X x ∧ ∀ i∈l, x i≤0 := by
  induction l generalizing X with
  | nil =>
    obtain ⟨x,n,_⟩ := h (fun _ => 0) (by simp)
    exact ⟨x,.single n,by simp⟩
  | cons i l ih =>
    obtain ⟨m,k⟩ := List.nodup_cons.mp nd
    obtain ⟨v,b,c⟩ := ih k (h.cut m)
    refine ⟨v,b.flat (fun _ r => (survivor r).2),?_⟩
    intro a z
    rcases List.mem_cons.mp z with rfl|q
    · exact b.under (fun _ r => (survivor r).1)
    · exact c _ q
end Offline2087.Dominance
