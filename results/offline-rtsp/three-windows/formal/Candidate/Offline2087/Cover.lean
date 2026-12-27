import Candidate.Offline2087.Grid

/-! Conversion of rectangular kernel reductions into an unordered-family
statement. The implementation checks *both* orders and both price signs
at interval 0. -/
namespace Offline2087.Price

def testPair (ys : List Col) (x : Col) (i k l : Nat) : Bool :=
  verify ys i k l 1 x && (i != 0 || verify ys i k l 0 x)

def testOne (ys : List Col) (x : Col) : Bool :=
  (List.range 4).all fun i =>
    (List.range (i+1)).all fun k =>
      (List.range (i+1)).all fun l => testPair ys x i k l

def testBlock (xs ys : List Col) := xs.all (testOne ys)

def Certified (xs ys : List Col) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, ∀ i ≤ 3, ∀ k ≤ i, ∀ l ≤ i, ∀ mode, Safe i k l mode x y

theorem prices_agree (i k l mode : Nat) (x y : Col) (h : i ≠ 0 ∨ mode ≠ 0) :
    Safe i k l mode x y ↔ Safe i k l 1 x y := by
  have eq : priceFactor i mode = priceFactor i 1 := by unfold priceFactor;grind
  unfold Safe lhs rhs
  rw [eq]

theorem testBlock_spec {xs ys : List Col} (left : Legal xs) (right : Legal ys) :
    testBlock xs ys = true ↔ Certified xs ys := by
  simp only [testBlock,testOne,testPair,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    Bool.or_eq_true,bne_iff_ne]
  constructor
  · intro h x mx y my i hi k hk l hl mode
    have h₁ := left x mx
    obtain ⟨r,s⟩ := h x mx i (by omega) k (by omega) l (by omega)
    by_cases g : i ≠ 0 ∨ mode ≠ 0
    · rw [prices_agree i k l mode x y g]
      exact (verify_spec right hi k l 1 h₁).mp r y my
    · have mz : mode = 0 := by grind
      have t := s.resolve_left (by grind)
      rw [mz]
      exact (verify_spec right hi k l 0 h₁).mp t y my
  · intro h x mx i hi k hk l hl
    have t := verify_spec right (i:=i) (by omega) k l
    exact ⟨(t 1 (left x mx)).mpr (fun y my => h x mx y my i (by omega) k (by omega) l (by omega) 1),
      .inr ((t 0 (left x mx)).mpr (fun y my => h x mx y my i (by omega) k (by omega) l (by omega) 0))⟩

theorem legal_grid : Legal grid := fun x m => (grid_spec x).mp m

theorem combine_left {xs zs ys : List Col} (h : Certified xs ys) (j : Certified zs ys) :
    Certified (xs++zs) ys := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (j x)

theorem combine_right {xs zs ys : List Col} (h : Certified xs ys) (j : Certified xs zs) :
    Certified xs (ys++zs) := by
  intro x hx y hy
  exact (List.mem_append.mp hy).elim (h x hx y) (j x hx y)

theorem universal {xs ys : List Col} (h : Certified xs ys)
    (l : ∀ x : Col, x.legal → x ∈ xs) (r : ∀ y : Col, y.legal → y ∈ ys) :
    ∀ (x y : Col), x.legal → y.legal →
       ∀ i ≤ 3, ∀ k ≤ i, ∀ k' ≤ i, ∀ mode, Safe i k k' mode x y := by
  intro x y hx hy
  exact h x (l x hx) y (r y hy)

end Offline2087.Price
