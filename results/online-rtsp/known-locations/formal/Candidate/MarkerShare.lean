import Candidate.CirclePartition
namespace OnlineRTSP.Circle
open Network
variable {V : Type} {d : Space V} {o v u : V} {l vs : List V} {R h x y p q t s : Rat}
    {a b : List (V × Rat)} {z : V × Rat}


def stops (d : Space V) (o : V) (l : List V) (h : Rat) :=
  (first d o l).flatMap (fun z => teeth z.2 (via d o o l) h)

def offsets (d : Space V) (o : V) (l : List V) (h : Rat) :=
  points (stops d o l h) (via d o o l)

theorem unique_time (uniq : (a.map Prod.fst).Nodup)
    (t : (u,p) ∈ a) (z : (u,q) ∈ a) : p=q := by
  induction a with
  | nil => contradiction
  | cons v a ih =>
    obtain ⟨m,k⟩ := List.nodup_cons.mp uniq
    rcases List.mem_cons.mp t with rfl|n <;> rcases List.mem_cons.mp z with f|w
    · exact (Prod.mk.inj f).2.symm
    · exact False.elim (m (List.mem_map.mpr ⟨_,w,rfl⟩))
    · exact False.elim (m (List.mem_map.mpr ⟨_,n,by rw [←f]⟩))
    · exact ih k n w

theorem one_time (nd : l.Nodup) (m : (v,p) ∈ first d o l) (x h : Rat) :
    v ∈ window (turn d o l) x h ↔ eitherCopy p (via d o o l) h x := by
  have k : ((first d o l).map Prod.fst).Nodup := by rw [first,stamps_map];exact nd
  rw [turn,repeat_loop,window_join,List.mem_append,window_iff,window_iff]
  constructor
  · rintro (⟨z,a,b⟩|⟨z,a,b⟩)
    · left;rwa [unique_time k m a]
    · obtain ⟨⟨u,r⟩,n,e⟩ := List.mem_map.mp a
      change (u,r+via d o o l)=(v,z) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      right;rwa [unique_time k m n]
  · rintro (a|b)
    · exact .inl ⟨_,m,a⟩
    · exact .inr ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,b⟩

variable [DecidableEq V]
def inclusion (d : Space V) (o : V) (l : List V) (h : Rat) (v : V) (x : Rat) : Rat :=
  if v ∈ window (turn d o l) x h then 1 else 0

theorem marginal (nd : l.Nodup) (m : v ∈ l) (pos : 0 < via d o o l)
    (nn : 0 ≤ q) (hi : q ≤ 1) :
    let R := via d o o l
    let h := R*q
    Mean (stops d o l h) R (inclusion d o l h v) q ∧
    Mean (stops d o l h) R (fun x => 1-inclusion d o l h v x) (1-q) := by
  have a : v ∈ (first d o l).map Prod.fst := by rw [first,stamps_map];exact m
  obtain ⟨⟨v,p⟩,hit,rfl⟩ := List.mem_map.mp a
  obtain ⟨z,endAt⟩ := upper_of_stamp hit
  let R := via d o o l
  have f : inclusion d o l (R*q) v=pct p R (R*q) := by
    funext t;simp only [inclusion,pct,one_time nd hit,R]
  have local0 : teeth p R (R*q) ⊆ stops d o l (R*q) :=
    fun _ y => List.mem_flatMap.mpr ⟨_,hit,y⟩
  have h := Rat.mul_nonneg (Rat.le_of_lt pos) nn
  have bound : R*q ≤ R := by
    have k := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt pos)
    rw [Rat.mul_one] at k;exact k
  change Mean (stops d o l (R*q)) R (inclusion d o l (R*q) v) q ∧
    Mean (stops d o l (R*q)) R (fun x => 1-inclusion d o l (R*q) v x) (1-q)
  rw [f]
  exact ⟨pct_mean pos z endAt h bound rfl local0,outside_mean pos z endAt h bound rfl local0⟩

end OnlineRTSP.Circle
