import Candidate.CutBound

/-! Appendix D.4. The finite prefix lemma supplies an actual circular
block of marked departures. The last *departure* counts, while its
outgoing link is not billed. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network
variable {A : Type}

theorem best_prefix (l : List A) (f : A → Rat) :
    ∃ a b, l=a++b ∧ ∀ c d, l=c++d → sumOn a f ≤ sumOn c f := by
  induction l with
  | nil =>
    refine ⟨[],[],rfl,?_⟩
    intro c d h;have z := List.append_eq_nil_iff.mp h.symm;rw [z.1];exact Rat.le_refl
  | cons x xs ih =>
    obtain ⟨a,b,e,k⟩ := ih
    by_cases m : f x+sumOn a f ≤ 0
    · refine ⟨x::a,b,by rw [e];rfl,?_⟩
      intro c d h
      cases c with
      | nil => exact m
      | cons u c =>
        obtain ⟨rfl,t⟩ := List.cons.inj h
        exact Rat.add_le_add_left.mpr (k c d t)
    · refine ⟨[],x::xs,rfl,?_⟩
      intro c d h
      cases c with
      | nil => exact Rat.le_refl
      | cons u c =>
        obtain ⟨rfl,t⟩ := List.cons.inj h
        have := k c d t
        change (0:Rat) ≤ _ + sumOn c f
        grind

theorem rotate_nonnegative (l : List A) (f : A → Rat) (h : 0 ≤ sumOn l f) :
    ∃ a b, l=a++b ∧ ∀ c d, b++a=c++d → 0 ≤ sumOn c f := by
  obtain ⟨a,b,e,k⟩ := best_prefix l f
  refine ⟨a,b,e,?_⟩
  intro c d eq
  rcases List.append_eq_append_iff.mp eq with ⟨z,u,v⟩ | ⟨z,u,v⟩
  · have m := k z (d++b) (by rw [e,v,List.append_assoc])
    rw [e,sum_append] at h
    rw [u,sum_append]
    grind
  · have m := k (a++c) z (by rw [e,u,List.append_assoc])
    rw [sum_append] at m;grind

theorem cut_at (l : List A) (w : A → Rat) (u : Rat) (p : 0<u) (r : u ≤ sumOn l w) :
    ∃ a x b, l=a++x::b ∧ sumOn a w < u ∧ u ≤ sumOn a w+w x := by
  induction l generalizing u with
  | nil => change u ≤ 0 at r;grind
  | cons y ys ih =>
    by_cases h : u ≤ w y
    · exact ⟨[],y,ys,rfl,p,by change u ≤ 0+w y;grind⟩
    · change u ≤ w y+sumOn ys w at r
      obtain ⟨a,x,b,e,f,g⟩ := ih (u-w y) (by grind) (by grind)
      refine ⟨y::a,x,b,by rw [e];rfl,?_,?_⟩
      · change w y+sumOn a w < _;grind
      · change _ ≤ w y+sumOn a w+w x;grind

def selected (l : List A) (a : List A) (x : A) :=
  ∃ u v b, l=u++v ∧ v++u=a++x::b

theorem selected_short (l : List A) (w p : A → Rat) (θ : Rat)
    (positive : 0 < sumOn l w) (prize : 0 ≤ sumOn l p) (lo : 0 < θ) (hi : θ ≤ 1) :
    ∃ a x, selected l a x ∧ sumOn a w < θ*sumOn l w ∧
      θ*sumOn l p ≤ sumOn (a++[x]) p := by
  let T := sumOn l w
  let B := sumOn l p
  let f := fun v => T*p v+(-B)*w v
  have score (u : List A) : sumOn u f=T*sumOn u p+(-B)*sumOn u w := by
    unfold f;rw [sumOn_add,sum_left,sum_left]
  have nn : 0 ≤ sumOn l f := by rw [score];unfold T B;grind
  obtain ⟨u,v,h,m⟩ := rotate_nonnegative l f nn
  have same : sumOn (v++u) w=T := by unfold T;rw [h,sum_append,sum_append];grind
  have q : θ*T ≤ sumOn (v++u) w := by
    rw [same]
    have := Rat.mul_le_mul_of_nonneg_right hi (Rat.le_of_lt positive)
    rw [Rat.one_mul] at this;exact this
  obtain ⟨a,x,b,e,g,k⟩ := cut_at _ w (θ*T) (Rat.mul_pos lo positive) q
  refine ⟨a,x,⟨u,v,b,h,e⟩,g,?_⟩
  have z := m (a++[x]) b (by rw [e,List.append_assoc,List.singleton_append])
  rw [score] at z
  have t : θ*T ≤ sumOn (a++[x]) w := by
    rw [sum_append];change _ ≤ _+(w x+0);grind
  have j := Rat.mul_le_mul_of_nonneg_left t prize
  apply Rat.le_of_mul_le_mul_left _ positive
  change T*(θ*B) ≤ T*sumOn (a++[x]) p
  change B*(θ*T) ≤ B*sumOn (a++[x]) w at j
  grind

theorem selected_embed {l a : List A} {x : A} (s : selected l a x) :
    ∃ s t, l++l=s++a++x::t := by
  obtain ⟨u,v,b,h,e⟩ := s
  refine ⟨u,b++v,?_⟩
  rw [h,List.append_assoc,List.append_assoc]
  calc
    _ = u++((v++u)++v) := by simp only [List.append_assoc]
    _ = _ := by simp only [e,List.append_assoc,List.cons_append]

theorem selected_nodup {l a : List A} {x : A} (s : selected l a x)
    (h : l.Nodup) : (a++[x]).Nodup := by
  obtain ⟨u,v,b,g,k⟩ := s
  rw [g] at h
  have p : (u++v).Perm (v++u) := List.perm_append_comm
  have q := p.nodup_iff.mp h
  rw [k,show a++x::b=(a++[x])++b by simp] at q
  exact q.sublist (List.sublist_append_left ..)

end Offline2087.Quota
