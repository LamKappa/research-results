import Candidate.SortieBits
namespace OnlineRTSP.Circle
open Network

def quiet (breaks : List Rat) (x y : Rat) :=
  ∀ t ∈ breaks, t ≤ x ∨ y ≤ t

def points (breaks : List Rat) (R : Rat) :=
  R::(breaks.filter (fun t => decide (0<t) && decide (t ≤ R)))

theorem point_iff {t R : Rat} {breaks : List Rat} : t ∈ points breaks R ↔
    t=R ∨ t ∈ breaks ∧ 0<t ∧ t≤R := by simp [points]

theorem point_range {t R : Rat} {breaks : List Rat} (pos : 0<R) (m : t ∈ points breaks R) :
    0<t ∧ t≤R := by rw [point_iff] at m;grind

structure Primitive (breaks : List Rat) (R : Rat) (f F : Rat → Rat) : Prop where
  step : ∀ x y, 0 ≤ x → x < y → y ≤ R → quiet breaks x y →
    F y-F x=(y-x)*f y

def Mean (breaks : List Rat) (R : Rat) (f : Rat → Rat) (A : Rat) :=
  ∃ F, Primitive breaks R f F ∧ F R-F 0=R*A

variable {breaks : List Rat} {R A B a b : Rat} {f g F G : Rat → Rat}

theorem interval (p : Primitive breaks R f F) (val : ∀ y ∈ points breaks R, B ≤ f y)
    (l : List Rat) (lo : 0 ≤ a) (lt : a<b) (right : b ∈ points breaks R) (endAt : b ≤ R)
    (part : ∀ t ∈ breaks, a<t → t<b → t ∈ l) :
    (b-a)*B ≤ F b-F a := by
  induction l generalizing a b with
  | nil =>
    have k : quiet breaks a b := by
      intro t m;have z := part _ m;simp only [List.not_mem_nil] at z;grind
    rw [p.step _ _ lo lt endAt k]
    exact Rat.mul_le_mul_of_nonneg_left (val _ right) (by grind)
  | cons q l ih =>
    by_cases mid : q ∈ breaks ∧ a<q ∧ q<b
    · have mem := point_iff.mpr (Or.inr ⟨mid.1,show 0<q by grind,
        show q ≤ R by grind⟩)
      have left := ih lo mid.2.1 mem (by grind) (by
        intro z m u v
        exact (List.mem_cons.mp (part _ m u (by grind))).resolve_left (by grind))
      have right0 := ih (a:=q) (by grind) mid.2.2 right endAt (by
        intro z m u v
        exact (List.mem_cons.mp (part _ m (by grind) v)).resolve_left (by grind))
      grind
    · exact ih lo lt right endAt (fun z m u v =>
        (List.mem_cons.mp (part z m u v)).resolve_left (by grind))

theorem Mean.lower (h : Mean breaks R f A) (pos : 0<R)
    (val : ∀ y ∈ points breaks R, B ≤ f y) : B ≤ A := by
  obtain ⟨F,p,eq⟩ := h
  have bound := interval p val breaks Rat.le_refl pos (.head _) Rat.le_refl (fun _ m _ _ => m)
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [←eq]
  exact Rat.le_trans (by grind) bound

theorem Mean.congr (h : Mean breaks R f A)
    (same : ∀ t, 0<t → t≤R → f t=g t) : Mean breaks R g A := by
  obtain ⟨F,m,c⟩ := h
  refine ⟨F,⟨?_⟩,c⟩
  intro x y a b p q
  rw [←same y (by grind) p];exact m.step x y a b p q

theorem const_mean (breaks : List Rat) (R c : Rat) :
    Mean breaks R (fun _ => c) c := by
  exact ⟨fun x => x*c,⟨fun _ _ _ _ _ _ => by grind⟩,by grind⟩

theorem Mean.add (e : Mean breaks R f A) (t : Mean breaks R g B) :
    Mean breaks R (fun x => f x+g x) (A+B) := by
  obtain ⟨F,p,c⟩ := e;obtain ⟨G,r,u⟩ := t
  refine ⟨fun x => F x+G x,⟨?_⟩,by grind⟩
  intro x y a b k q
  have := p.step _ _ a b k q;have := r.step _ _ a b k q;grind

theorem Mean.scale (e : Mean breaks R f A) (c : Rat) :
    Mean breaks R (fun x => c*f x) (c*A) := by
  obtain ⟨F,p,k⟩ := e
  refine ⟨fun x => c*F x,⟨?_⟩,by have := congrArg (fun x => c*x) k;grind⟩
  intro x y a b u q
  have := congrArg (fun x => c*x) (p.step x y a b u q);grind

theorem mean_sum {I : Type} (l : List I) {v : I → Rat → Rat} {w : I → Rat}
    (laws : ∀ i ∈ l, Mean breaks R (v i) (w i)) :
    Mean breaks R (fun x => sumOn l (fun i => v i x)) (sumOn l w) := by
  induction l with
  | nil => exact const_mean breaks R 0
  | cons a l ih => exact (laws a (.head _)).add (ih (fun _ m => laws _ (.tail _ m)))

end OnlineRTSP.Circle
