import RP.SF167.Display

namespace R67.Pricing
noncomputable section
open Finset Price
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P : Finset E} {h : History E}
    {i j : Mask D}

/-- An outer family of levels and an inner family of lists can be
flattened using their actual product weights. No comparison tree is an input. -/
structure Panel (g : Net V E D) (P : Finset E) (h : History E) where
  size : ℕ
  menu : Fin size → Display g P h
  mass : Fin size → ℚ
  positive : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Panel
variable (A : Panel g P h)
def mean (f : Fin A.size → ℚ) := ∑ j, A.mass j*f j
def avg (f : Fin A.size → Mask D → ℚ) (i : Mask D) := A.mean (fun j => f j i)

theorem upper {f : Fin A.size → ℚ} {q} (h : ∀ j, f j ≤ q) : A.mean f ≤ q := by
  have he := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (h j) (A.positive j)
  rw [← sum_mul,A.total,one_mul] at he
  exact he

theorem lower {f : Fin A.size → ℚ} {q} (h : ∀ j, q ≤ f j) : q ≤ A.mean f := by
  have he := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (h j) (A.positive j)
  rw [← sum_mul,A.total,one_mul] at he
  exact he

variable (hh : g.Progress P g.cost h) (T : Atlas)
variable {s : Mask D → ℚ} (hs : announced g P h s)
def board (j : Fin A.size) := display hh (A.menu j) hs
def rate (j : Fin A.size) (i : Mask D) :=
  let M := A.board hh hs j
  (M.act T (M.choose T) i).v
def level (s : Mask D → ℚ) (i : Mask D) :=
  if hu : announced g P h s then A.avg (A.rate hh T hu) i else 0

theorem rate_ok (j : Fin A.size) (hi : i ∈ g.labels P h) :
    0 ≤ A.rate hh T hs j i ∧ A.rate hh T hs j i ≤ massCap := by
  let M := A.board hh hs j
  have h := (M.paid T (M.optimal T).1 hi).range
  exact ⟨Action.credit h,h.2.2.1⟩
theorem rate_zero (j : Fin A.size) (hi : i ∈ g.labels P h)
    (he : cap (priority g P h i) ≤ s i) : A.rate hh T hs j i = 0 := by
  let M := A.board hh hs j
  exact M.frozen T (M.optimal T).1 hi he

theorem level_ok (hi : i ∈ g.labels P h) :
    0 ≤ A.level hh T s i ∧ A.level hh T s i ≤ massCap := by
  unfold level
  split
  next hu => exact ⟨A.lower (fun j => (A.rate_ok hh T hu j hi).1),
    A.upper (fun j => (A.rate_ok hh T hu j hi).2)⟩
  exact ⟨le_rfl,cap_pos.le⟩

theorem off {hp : (g.labels P h).Nonempty} (hs : Auction.pricesOK (desk g P h hp) s)
    (hi : i ∈ g.labels P h) (he : (desk g P h hp).cap i ≤ s i) :
    A.level hh T ((desk g P h hp).shown s) i = 0 := by
  have hv := within_cap hs
  rw [level,dite_eq_left hv]
  unfold avg mean
  apply sum_eq_zero
  intro j _
  have hx : cap (priority g P h i) ≤ (desk g P h hp).shown s i :=
    le_min le_rfl he
  exact mul_eq_zero_of_right _ (A.rate_zero hh T hv j hi hx)

def bill (w : Mask D → ℚ) (j : Fin A.size) :=
  ∑ i ∈ g.labels P h, p*(s i*g.publicTime P h i-r*w i)*A.rate hh T hs j i
theorem account {hp : (g.labels P h).Nonempty} (w : Mask D → ℚ) :
    (desk g P h hp).account s (A.level hh T s) w = A.mean (A.bill hh T hs w) := by
  unfold Auction.Desk.account
  change (∑ i ∈ g.labels P h, p*(s i*g.publicTime P h i-r*w i)*A.level hh T s i) = _
  simp only [level,dite_eq_left hs,avg,mean,bill,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end Panel
end
end R67.Pricing
