import Candidate.Offline2087.DualStep
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type} {a : Parts V} {e : Edge V} {z : List (Lot V)}

def speed (l : Parts V) (e : Edge V) := sumOn l (fun C => Quota.bit (crosses C e))
theorem speed_nn (l : Parts V) (e : Edge V) : 0 ≤ speed l e := nn_sum (fun _ _ => bit_nn _)

theorem speed_open {b : Parts V} (sub : b ⊆ a) (p : 0 < speed b e) : openEdge a e := by
  have h : speed b e = ((meeting b e).length:Rat) := by
    have t := sumOn_constant (meeting b e) 1
    rw [Rat.mul_one,meeting,Join.sum_mask] at t;exact t
  rw [h] at p
  obtain ⟨C,m⟩ := List.exists_mem_of_length_pos (Rat.natCast_pos.mp p)
  exact ⟨C,sub (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩

theorem speed_lower (m : openEdge a e) : 1 ≤ speed a e := by
  obtain ⟨C,u,k⟩ := m
  have t := member_le (fun D _ => bit_nn (crosses D e)) u
  rw [k] at t;exact t

theorem one_or_two (h : Partition a) {b : Parts V} (s : b.Sublist a)
    (p : 0 < speed b e) : speed b e=1 ∨ speed b e=2 := by
  obtain ⟨X,Y,l,q⟩ := h.split (speed_open s.subset p)
  have k : (meeting a e).length=2 := by
    have t := q.old.filter (fun C => crosses C e)
    have x : crosses X e=true := by simp [crosses,q.Xs,q.Xt]
    have y : crosses Y e=true := by simp [crosses,q.Ys,q.Yt]
    have r : l.filter (fun C => crosses C e)=[] := List.filter_eq_nil_iff.mpr
      (fun B m => by obtain ⟨u,v⟩ := q.neither _ m;simp [crosses,u,v])
    simp only [List.filter_cons,x,y,ite_true,r] at t
    exact t.length_eq
  have n : (meeting b e).length ≤ (meeting a e).length := (s.filter _).length_le
  have t := sumOn_constant (meeting b e) 1
  rw [Rat.mul_one] at t
  have z : speed b e=((meeting b e).length:Rat) := by
    rw [←t,meeting,Join.sum_mask];rfl
  rw [z] at p ⊢
  have := Rat.natCast_pos.mp p
  have d : (meeting b e).length=1 ∨ (meeting b e).length=2 := by omega
  rcases d with k|k <;> rw [k,Rat.natCast_ofNat] <;> simp

theorem load_step (B : Parts V) (e : Edge V) (z : List (Lot V)) (dt : Rat) :
    Quota.load ((Segment.mk B dt).lots++z) e = dt*speed B e+Quota.load z e := by
  unfold Quota.load speed
  rw [sum_append,Segment.lots,sum_map,←sum_left]
  apply congrArg (·+sumOn z (useOn e))
  apply sumOn_congr;intro C _
  simp only [useOn,Quota.bit]
  split <;> grind

theorem stays {e : Edge V}
    (s : ∀ C ∈ a, C e.1=C e.2) {b : Parts V} (u : b ⊆ a) :
    speed b e=0 := by
  have v (C : Side V) (m : C ∈ b) : Quota.bit (crosses C e)=0 := by
    simp [crosses,s _ (u m),Quota.bit]
  rw [speed,sumOn_congr _ v,all_zero]

theorem higher (a : Parts V) (dt : Rat) (n : 0 ≤ dt) (S : Side V)
    (vs : List V) (z : List (Lot V)) :
    debt vs z S ≤ debt vs ((Segment.mk a dt).lots++z) S := by
  unfold debt
  rw [sum_append]
  have v : 0 ≤ sumOn (Segment.mk a dt).lots
      (fun t => if inside vs t.side S then t.amount else 0) := by
    apply nn_sum;intro t m;obtain ⟨C,_,rfl⟩ := List.mem_map.mp m
    split
    · exact n
    · exact Rat.le_refl
  grind

theorem still_full {vs : List V} {o : V} {p : V → Rat} {lam : Rat} {S : Side V}
    {dt : Rat} (n : 0 ≤ dt) (B : Parts V)
    (h : Budget vs o ((Segment.mk B dt).lots++z) p lam)
    (t : Saturated vs o p z lam S) :
    Saturated vs o p ((Segment.mk B dt).lots++z) lam S :=
  ⟨t.1,Rat.le_antisymm (h.localBound S t.1)
    (by rw [←t.2];exact higher _ _ n _ _ _)⟩

end Offline2087.Growth
