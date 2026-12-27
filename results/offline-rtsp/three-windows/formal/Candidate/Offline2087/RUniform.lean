import Candidate.Offline2087.RCauchy
namespace Offline2087.Completion

/-- Uniform continuity on each bounded square. -/
def Stable (f : Rat → Rat → Rat) :=
  ∀ K : Rat, 0<K → ∀ e : Rat, 0<e → ∃ d : Rat, 0<d ∧
    ∀ a b c z, box K a → box K z → close d a c → close d b z → f a b ≤ f c z+e

theorem bounded_pair (x y : Seq) :
    ∃ K : Rat, 0<K ∧ (∀ n, box K (x.val n)) ∧ (∀ n, box K (y.val n)) := by
  obtain ⟨A,p,t⟩ := x.bounded
  obtain ⟨B,q,u⟩ := y.bounded
  exact ⟨A+B,by grind,fun n => by have := t n;unfold box at *;grind,
    fun n => by have := u n;unfold box at *;grind⟩

variable {f : Rat → Rat → Rat}
def zip (p : Stable f) (x y : Seq) : Seq where
  val n := f (x.val n) (y.val n)
  regular e pos := by
    obtain ⟨K,a,b,c⟩ := bounded_pair x y
    obtain ⟨d,d₀,h⟩ := p K a e pos
    obtain ⟨u,x₀⟩ := x.regular d d₀
    obtain ⟨v,y₀⟩ := y.regular d d₀
    refine ⟨max u v, fun n i m j => h _ _ _ _ (b n) (c m) ?_ ?_⟩
    · exact ⟨x₀ n (by omega) m (by omega),x₀ m (by omega) n (by omega)⟩
    · exact ⟨y₀ n (by omega) m (by omega),y₀ m (by omega) n (by omega)⟩

theorem zip_le (p : Stable f) (x y v w : Seq) (h : same x v) (k : same y w) :
    below (zip p x y) (zip p v w) := by
  intro e pos
  obtain ⟨K,a,b,c⟩ := bounded_pair x w
  obtain ⟨d,d₀,hf⟩ := p K a e pos
  obtain ⟨i,u⟩ := h.near d d₀
  obtain ⟨j,t⟩ := k.near d d₀
  exact ⟨max i j,fun n q => hf _ _ _ _ (b n) (c n) (u n (by omega)) (t n (by omega))⟩

def lift (p : Stable f) (x y : R) : R :=
  Quotient.lift₂ (s₁:=relation) (s₂:=relation) (fun a b => mk (zip p a b)) (by
    intro a b c d h k
    exact sound.mpr ⟨zip_le p a b c d h k,zip_le p c d a b ⟨h.2,h.1⟩ ⟨k.2,k.1⟩⟩) x y

theorem mul_box {K d x y : Rat} (a : box K x) (b : box d y) :
    x*y≤K*d := by
  unfold box at *
  have p : 0≤d := by grind
  by_cases h : 0≤x
  · have := Rat.mul_le_mul_of_nonneg_left b.2 h
    have := Rat.mul_le_mul_of_nonneg_right a.2 p
    grind
  · have := Rat.mul_le_mul_of_nonneg_left b.1 (show 0≤-x by grind)
    have := Rat.mul_le_mul_of_nonneg_right a.1 p
    grind

theorem stable_mul : Stable (· * ·) := by
  intro K k e h
  let d := e/(2*K)
  have pos : 0<2*K := by grind
  have exactD : d*(2*K)=e := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  refine ⟨d,(Rat.mul_pos_iff_of_pos_right pos).mp (by rw [exactD];exact h),?_⟩
  intro a b c z u v h₁ h₂
  have a₁ := mul_box u (show box d (b-z) by unfold box;unfold close at h₂;grind)
  have a₂ := mul_box v (show box d (a-c) by unfold box;unfold close at h₁;grind)
  grind

theorem stable_add : Stable (· + ·) := by
  intro K k e h
  refine ⟨e/2,by grind,?_⟩
  intro a b c z _ _ u v
  unfold close at u v;grind
theorem stable_sub : Stable (· - ·) := by
  intro K k e h
  refine ⟨e/2,by grind,?_⟩
  intro a b c z _ _ u v
  unfold close at u v;grind
theorem stable_max : Stable max := by
  intro K k e h
  refine ⟨e,h,?_⟩
  intro a b c z _ _ u v
  unfold close at u v;grind
theorem stable_min : Stable min := by
  intro K k e h
  refine ⟨e,h,?_⟩
  intro a b c z _ _ u v
  unfold close at u v;grind

instance : Add R := ⟨lift stable_add⟩
instance : Sub R := ⟨lift stable_sub⟩
instance : Mul R := ⟨lift stable_mul⟩
instance : Min R := ⟨lift stable_min⟩
instance : Max R := ⟨lift stable_max⟩

theorem add_mk (x y : Seq) : mk x + mk y = mk (zip stable_add x y) := rfl
theorem sub_mk (x y : Seq) : mk x - mk y = mk (zip stable_sub x y) := rfl
theorem mul_mk (x y : Seq) : mk x * mk y = mk (zip stable_mul x y) := rfl
theorem min_mk (x y : Seq) : min (mk x) (mk y) = mk (zip stable_min x y) := rfl
theorem max_mk (x y : Seq) : max (mk x) (mk y) = mk (zip stable_max x y) := rfl

theorem max_right {a b : R} (h : a≤b) : max a b=b := by
  obtain ⟨x,rfl⟩ := represent a
  obtain ⟨y,rfl⟩ := represent b
  rw [max_mk]
  apply sound.mpr
  constructor
  · intro d p
    obtain ⟨k,v⟩ := order.mp h d p
    refine ⟨k,fun n u => ?_⟩
    change max (x.val n) (y.val n)≤_
    have := v n u;grind
  · apply below.point;intro n
    change y.val n≤max (x.val n) (y.val n);grind

theorem min_right {a b : R} (h : b≤a) : min a b=b := by
  obtain ⟨x,rfl⟩ := represent a
  obtain ⟨y,rfl⟩ := represent b
  rw [min_mk]
  apply sound.mpr
  constructor
  · apply below.point;intro n
    change min (x.val n) (y.val n)≤y.val n;grind
  · intro d p
    obtain ⟨k,v⟩ := order.mp h d p
    refine ⟨k,fun n u => ?_⟩
    change y.val n≤min (x.val n) (y.val n)+d
    have := v n u;grind

theorem max_bound {a b M : R} (h : a≤M) (k : b≤M) : max a b≤M := by
  obtain ⟨x,rfl⟩ := represent a
  obtain ⟨y,rfl⟩ := represent b
  obtain ⟨z,rfl⟩ := represent M
  rw [max_mk,order]
  intro d p
  obtain ⟨i,s⟩ := order.mp h d p
  obtain ⟨j,t⟩ := order.mp k d p
  refine ⟨max i j,fun n m => ?_⟩
  change max (x.val n) (y.val n)≤_
  have := s n (by omega)
  have := t n (by omega)
  grind

end Offline2087.Completion
