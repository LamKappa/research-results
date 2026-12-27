import Candidate.Offline2087.RUniform

namespace Offline2087.Completion
/-- A witnessed representative. Equations below do not choose compatible
representatives from each occurrence separately. -/
def Tracks (s : Nat → Rat) (x : R) := ∃ a : Seq, (∀ n, a.val n=s n) ∧ mk a=x
theorem follows (a : Seq) : Tracks a.val (mk a) := ⟨a,fun _ => rfl,rfl⟩
theorem fixed (q : Rat) : Tracks (fun _ => q) (embed q) := follows (constant q)
namespace Tracks
variable {a b c : Nat → Rat} {x y z : R}
theorem congr (p : Tracks a x) (e : ∀ n, a n=b n) : Tracks b x := by
  rw [←funext e];exact p
theorem transport (p : Tracks a x) (f : Rat → Rat → Rat) (u : Stable f)
    (q : Tracks b y) : Tracks (fun n => f (a n) (b n)) (lift u x y) := by
  obtain ⟨v,s,rfl⟩ := p
  obtain ⟨w,t,rfl⟩ := q
  refine ⟨zip u v w,fun n => ?_,rfl⟩
  change f _ _ = _
  rw [s,t]
theorem add (p : Tracks a x) (q : Tracks b y) :
    Tracks (fun n => a n + b n) (x+y) := p.transport _ stable_add q
theorem sub (p : Tracks a x) (q : Tracks b y) :
    Tracks (fun n => a n - b n) (x-y) := p.transport _ stable_sub q
theorem mul (p : Tracks a x) (q : Tracks b y) :
    Tracks (fun n => a n * b n) (x*y) := p.transport _ stable_mul q
theorem maximum (p : Tracks a x) (q : Tracks b y) :
    Tracks (fun n => max (a n) (b n)) (max x y) := p.transport _ stable_max q
theorem minimum (p : Tracks a x) (q : Tracks b y) :
    Tracks (fun n => min (a n) (b n)) (min x y) := p.transport _ stable_min q
theorem half (p : Tracks a x) :
    Tracks (fun n => a n / 2) (x*embed (1/2)) := (p.mul (fixed _)).congr (by intro n;grind)
theorem le (p : Tracks a x) (q : Tracks b y) (h : ∀ n, a n≤b n) : x≤y := by
  obtain ⟨v,s,rfl⟩ := p
  obtain ⟨w,t,rfl⟩ := q
  apply order.mpr
  exact below.point (fun n => by rw [s,t];exact h n)
theorem same_limit (p : Tracks a x) (q : Tracks a y) : x=y :=
  equal (p.le q (fun _ => Rat.le_refl)) (q.le p (fun _ => Rat.le_refl))
end Tracks

def unit (x : R) := embed 0 ≤ x ∧ x ≤ embed 1
def clamp (x : Rat) := min 1 (max 0 x)
theorem in_unit {x : R} (p : unit x) :
    ∃ s, Tracks s x ∧ ∀ n, 0≤s n ∧ s n≤1 := by
  obtain ⟨a,rfl⟩ := represent x
  have u := (fixed 1).minimum ((fixed 0).maximum (follows a))
  rw [max_right p.1,min_right p.2] at u
  exact ⟨_,u,by intro n;grind⟩

/-- Three ordered real coordinates admit a *single* family of ordered
rational realizations, including when two coordinates coincide. -/
theorem ordered_reps {x y z : R} (lo : embed 0≤x) (h : x≤y) (k : y≤z)
    (hi : z≤embed 1) :
    ∃ a b c, Tracks a x ∧ Tracks b y ∧ Tracks c z ∧
      ∀ n, 0≤a n ∧ a n≤b n ∧ b n≤c n ∧ c n≤1 := by
  obtain ⟨a,t,ax⟩ := in_unit ⟨lo,le_trans h (le_trans k hi)⟩
  obtain ⟨b,u,by'⟩ := in_unit ⟨le_trans lo h,le_trans k hi⟩
  obtain ⟨c,v,cz⟩ := in_unit ⟨le_trans (le_trans lo h) k,hi⟩
  have q := t.maximum u
  rw [max_right h] at q
  have r := q.maximum v
  rw [max_right k] at r
  exact ⟨a,_,_,t,q,r,fun n => by have := ax n;have := by' n;have := cz n;grind⟩

theorem max_left {a b : R} (h : b≤a) : max a b=a := by
  apply equal (max_bound (le_refl a) h)
  obtain ⟨x,rfl⟩ := represent a
  obtain ⟨y,rfl⟩ := represent b
  exact (follows x).le ((follows x).maximum (follows y)) (by intro n;grind)
theorem sign_discount {a f g : R} (h : f≤g) :
    (a≤embed 0 → max (f*a) (g*a) = f*a) ∧
    (embed 0≤a → max (f*a) (g*a) = g*a) := by
  obtain ⟨x,rfl⟩ := represent a
  obtain ⟨u,rfl⟩ := represent f
  obtain ⟨v,rfl⟩ := represent g
  have m := (follows u).maximum (follows v)
  rw [max_right h] at m
  constructor
  · intro l
    have z := (fixed 0).minimum (follows x)
    rw [min_right l] at z
    apply max_left
    apply (m.mul z).le ((follows u).mul z)
    intro n
    have := Rat.mul_le_mul_of_nonneg_right
      (show u.val n ≤ max (u.val n) (v.val n) by grind)
      (show 0≤ -(min 0 (x.val n)) by grind)
    grind
  · intro l
    have z := (fixed 0).maximum (follows x)
    rw [max_right l] at z
    apply max_right
    exact ((follows u).mul z).le (m.mul z) (fun n =>
      Rat.mul_le_mul_of_nonneg_right (by grind) (by grind))
end Offline2087.Completion
