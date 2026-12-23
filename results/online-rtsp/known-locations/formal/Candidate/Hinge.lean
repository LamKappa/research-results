import Candidate.SupportCone
namespace OnlineRTSP.Deterministic

def Knot (l h k x : Rat) := l ≤ x ∧ x ≤ h ∧ (x=l ∨ x=h ∨ x=k)
def OnLeft (f : Rat → Rat) (l h : Rat) :=
  ∃ b q, ∀ x, l ≤ x → x ≤ h → f x = b+q*x

theorem on_line {l h x : Rat} {f : Rat → Rat} (low : l ≤ x) (high : x ≤ h)
    (a : OnLeft f l h) : f x ≤ f l ∨ f x ≤ f h := by
  obtain ⟨b,q,e⟩ := a
  have le : l ≤ h := Rat.le_trans low high
  rw [e x low high, e l Rat.le_refl le,e h le Rat.le_refl]
  by_cases p : 0 ≤ q
  · have := Rat.mul_le_mul_of_nonneg_left high p
    right;grind
  · have := Rat.mul_le_mul_of_nonneg_left low (show 0 ≤ -q by grind)
    left;grind

theorem peak {l h k x : Rat} {f : Rat → Rat} (low : l ≤ x) (high : x ≤ h)
    (left : ∀ r, r ≤ h → r ≤ k → OnLeft f l r)
    (right : ∀ r, l ≤ r → k ≤ r → OnLeft f r h) :
    ∃ v, Knot l h k v ∧ f x ≤ f v := by
  by_cases a : h ≤ k
  · rcases on_line low high (left h Rat.le_refl a) with e|e
    · exact ⟨l,by unfold Knot;grind,e⟩
    · exact ⟨h,by unfold Knot;grind,e⟩
  by_cases b : k ≤ l
  · rcases on_line low high (right l Rat.le_refl b) with e|e
    · exact ⟨l,by unfold Knot;grind,e⟩
    · exact ⟨h,by unfold Knot;grind,e⟩
  by_cases c : x ≤ k
  · rcases on_line low c (left k (by grind) Rat.le_refl) with e|e
    · exact ⟨l,by unfold Knot;grind,e⟩
    · exact ⟨k,by unfold Knot;grind,e⟩
  · rcases on_line (show k ≤ x by grind) high (right k (by grind) Rat.le_refl) with e|e
    · exact ⟨k,by unfold Knot;grind,e⟩
    · exact ⟨h,by unfold Knot;grind,e⟩

def hinge (p q r t e x y : Rat) := p*x+q*y+r*max 0 (t-e*x-y)

/-- A positive penalty fixes y to zero. With a=0, e=1, the only extra
    coordinate t/e is at or beyond the right endpoint. -/
theorem locked_peak {l h x e : Rat} (p q r t : Rat) (pos : 0 < e)
    (lo : l ≤ x) (hi : x ≤ h) :
    ∃ v, Knot l h (t/e) v ∧ hinge p q r t e x 0 ≤ hinge p q r t e v 0 := by
  apply peak (f:=fun x => hinge p q r t e x 0) lo hi
  · intro b _ right
    refine ⟨r*t,p-r*e,?_⟩
    intro u _ ub
    have c := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans ub right) (Rat.le_of_lt pos)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)] at c
    unfold hinge
    grind
  · intro b _ left
    refine ⟨0,p,?_⟩
    intro u bu _
    have c := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans left bu) (Rat.le_of_lt pos)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)] at c
    unfold hinge
    have z : max 0 (t-e*u-0) = 0 := by grind
    simp only [z];grind

def YEdge (t x y : Rat) := y=0 ∨ y=x ∨ y=min (t-x) x

theorem slice_peak {x y t : Rat} (p q r : Rat)
    (nn : 0 ≤ y) (bd : y ≤ x) :
    ∃ u, YEdge t x u ∧ hinge p q r t 1 x y ≤ hinge p q r t 1 x u := by
  have h : ∃ u, Knot 0 x (t-x) u ∧ hinge p q r t 1 x y ≤ hinge p q r t 1 x u := by
    apply peak (f:=fun y => hinge p q r t 1 x y) nn bd
    · intro b _ bk
      refine ⟨p*x+r*(t-x),q-r,?_⟩
      intro u _ ub
      unfold hinge
      grind
    · intro b _ kb
      refine ⟨p*x,q,?_⟩
      intro u bu _
      unfold hinge
      have z : max 0 (t-1*x-u) = 0 := by grind
      simp only [z];grind
  obtain ⟨v,⟨_,_,_⟩,ok⟩ := h
  exact ⟨v,by unfold YEdge;grind,ok⟩

theorem free_peak {x y l h t : Rat} (p q r : Rat)
    (nn : 0 ≤ y) (bd : y ≤ x) (lo : l ≤ x) (hi : x ≤ h) (clip : h ≤ t) :
    ∃ v u, Knot l h (t/2) v ∧ YEdge t v u ∧ hinge p q r t 1 x y ≤ hinge p q r t 1 v u := by
  obtain ⟨u,hu,ok⟩ := slice_peak p q r nn bd
  rcases hu with eq|eq|eq
  · subst u
    have h : ∃ v, Knot l h (t/2) v ∧ hinge p q r t 1 x 0 ≤ hinge p q r t 1 v 0 := by
      have f : OnLeft (fun w => hinge p q r t 1 w 0) l h := by
        refine ⟨r*t,p-r,?_⟩
        intro w _ wh;unfold hinge;grind
      rcases on_line lo hi f with e|e
      · exact ⟨l,by unfold Knot;grind,e⟩
      · exact ⟨h,by unfold Knot;grind,e⟩
    obtain ⟨v,hv,e⟩ := h
    exact ⟨v,0,hv,.inl rfl,Rat.le_trans ok e⟩
  · subst u
    have h : ∃ v, Knot l h (t/2) v ∧ hinge p q r t 1 x x ≤ hinge p q r t 1 v v := by
      apply peak (f:=fun w => hinge p q r t 1 w w) lo hi
      · intro b _ br
        refine ⟨r*t,p+q-2*r,?_⟩
        intro w _ wb;unfold hinge;grind
      · intro b _ rb
        refine ⟨0,p+q,?_⟩
        intro w bw _;unfold hinge
        have z : max 0 (t-1*w-w) = 0 := by grind
        simp only [z];grind
    obtain ⟨v,hv,e⟩ := h
    exact ⟨v,v,hv,.inr (.inl rfl),Rat.le_trans ok e⟩
  · subst u
    let f := fun w => hinge p q r t 1 w (min (t-w) w)
    have h : ∃ v, Knot l h (t/2) v ∧ f x ≤ f v := by
      apply peak (f:=f) lo hi
      · intro b _ br
        refine ⟨r*t,p+q-2*r,?_⟩
        intro w _ wb;unfold f hinge
        have z : min (t-w) w = w := by grind
        simp only [z];grind
      · intro b _ rb
        refine ⟨q*t,p-q,?_⟩
        intro w bw _;unfold f hinge
        have z : min (t-w) w = t-w := by grind
        simp only [z];grind
    obtain ⟨v,hv,e⟩ := h
    exact ⟨v,_,hv,.inr (.inr rfl),Rat.le_trans ok e⟩

end OnlineRTSP.Deterministic
