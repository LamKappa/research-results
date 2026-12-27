import Std

/-! Real domain for the two inequalities of (7).  We only need the
Cauchy construction, ring operations, and closed order. No oracle for
comparing real inputs is used by the routing algorithm. -/
namespace Offline2087.Completion

def box (K a : Rat) := -K ≤ a ∧ a ≤ K
def close (d a b : Rat) := a ≤ b+d ∧ b ≤ a+d

/-- Arbitrary rational Cauchy sequences, with no bound or modulus as data. -/
structure Seq where
  val : Nat → Rat
  regular : ∀ d : Rat, 0 < d → ∃ N, ∀ n ≥ N, ∀ m ≥ N, val n ≤ val m+d

theorem bound_prefix (x : Nat → Rat) (n : Nat) : ∃ K : Rat, 0<K ∧ ∀ k ≤ n, box K (x k) := by
  induction n with
  | zero =>
    refine ⟨max (x 0) (-(x 0)) + 1,by grind,fun k e => ?_⟩
    rw [show k=0 by omega];unfold box;grind
  | succ n ih =>
    obtain ⟨K,p,t⟩ := ih
    refine ⟨max K (max (x (n+1)) (-x (n+1))),by grind,fun k e => ?_⟩
    by_cases q : k≤n
    · have := t _ q;unfold box at *;grind
    · rw [show k=n+1 by omega];unfold box;grind

theorem Seq.bounded (x : Seq) : ∃ K : Rat, 0<K ∧ ∀ n, box K (x.val n) := by
  obtain ⟨N,h⟩ := x.regular 1 (by decide)
  obtain ⟨K,p,t⟩ := bound_prefix x.val N
  refine ⟨K+1,by grind,fun n => ?_⟩
  by_cases v : n≤N
  · have := t _ v;unfold box at *;grind
  · have := t _ (Nat.le_refl N)
    have a := h N (by omega) n (by omega)
    have b := h n (by omega) N (by omega)
    unfold box at *;grind

def below (x y : Seq) := ∀ d : Rat, 0<d → ∃ N, ∀ n ≥ N, x.val n ≤ y.val n+d

theorem below.point {x y : Seq} (h : ∀ n, x.val n≤y.val n) : below x y :=
  fun _ _ => ⟨0,fun n _ => by have := h n;grind⟩
theorem below.self (x : Seq) : below x x := point (fun _ => Rat.le_refl)

theorem below.trans {x y z : Seq} (h : below x y) (k : below y z) : below x z := by
  intro d p
  obtain ⟨u,a⟩ := h (d/2) (by grind)
  obtain ⟨v,b⟩ := k (d/2) (by grind)
  refine ⟨max u v,fun n m => ?_⟩
  have := a n (by omega)
  have := b n (by omega)
  grind

theorem below.total (x y : Seq) : below x y ∨ below y x := by
  by_cases h : ∀ N, ∃ n ≥ N, x.val n≤y.val n
  · left
    intro d p
    obtain ⟨u,a⟩ := x.regular (d/2) (by grind)
    obtain ⟨v,b⟩ := y.regular (d/2) (by grind)
    obtain ⟨k,hk,t⟩ := h (max u v)
    refine ⟨max u v, fun n m => ?_⟩
    have := a n (by omega) k (by omega)
    have := b k (by omega) n (by omega)
    grind
  · right
    have e : ∃ N, ¬∃ n ≥ N, x.val n≤y.val n := Classical.not_forall.mp h
    obtain ⟨k,t⟩ := e
    intro d p
    refine ⟨k,fun n a => ?_⟩
    have q : ¬ x.val n≤y.val n := fun b => t ⟨n,a,b⟩
    grind

def same (x y : Seq) := below x y ∧ below y x
instance relation : Setoid Seq where
  r := same
  iseqv := ⟨fun x => ⟨below.self x,below.self x⟩,fun h => ⟨h.2,h.1⟩,
    fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩

theorem same.near {x y : Seq} (h : same x y) (d : Rat) (p : 0<d) :
    ∃ N, ∀ n ≥ N, close d (x.val n) (y.val n) := by
  obtain ⟨u,a⟩ := h.1 d p
  obtain ⟨v,b⟩ := h.2 d p
  exact ⟨max u v,fun n e => ⟨a n (by omega),b n (by omega)⟩⟩

def R := Quotient relation
def mk (x : Seq) : R := Quotient.mk relation x
theorem represent (x : R) : ∃ a, mk a=x := Quotient.exists_rep x

instance : LE R where
  le x y := Quotient.lift₂ (s₁:=relation) (s₂:=relation) below
    (fun _ _ _ _ h k => propext ⟨fun p => h.2.trans (p.trans k.1),
      fun p => h.1.trans (p.trans k.2)⟩) x y

theorem order {x y : Seq} : mk x ≤ mk y ↔ below x y := Iff.rfl
theorem sound {x y : Seq} : mk x=mk y ↔ same x y := ⟨Quotient.exact (s:=relation) (a:=x) (b:=y),
  fun h => Quotient.sound (s:=relation) (a:=x) (b:=y) h⟩
theorem le_refl (x : R) : x ≤ x := by
  obtain ⟨a,rfl⟩ := represent x
  exact below.self a
theorem le_trans {x y z : R} (e : x≤y) (f : y≤z) : x≤z := by
  obtain ⟨a,rfl⟩ := represent x
  obtain ⟨b,rfl⟩ := represent y
  obtain ⟨c,rfl⟩ := represent z
  exact below.trans e f
theorem equal {x y : R} (e : x≤y) (f : y≤x) : x=y := by
  obtain ⟨a,rfl⟩ := represent x
  obtain ⟨b,rfl⟩ := represent y
  exact sound.mpr ⟨e,f⟩
theorem total (x y : R) : x≤y ∨ y≤x := by
  obtain ⟨a,rfl⟩ := represent x
  obtain ⟨b,rfl⟩ := represent y
  exact below.total a b

def constant (x : Rat) : Seq := ⟨fun _ => x,fun _ _ => ⟨0,fun _ _ _ _ => by grind⟩⟩
def embed (x : Rat) := mk (constant x)

theorem reflects (x y : Rat) : embed x ≤ embed y ↔ x ≤ y := by
  constructor
  · intro p
    by_cases h : x≤y
    · exact h
    have k : below (constant x) (constant y) := p
    obtain ⟨n,a⟩ := k ((x-y)/2) (by grind)
    have b : x≤y+(x-y)/2 := a n (by omega)
    grind
  · intro p;exact below.point (x:=constant x) (y:=constant y) (fun _ => p)
end Offline2087.Completion
