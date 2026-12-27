import Candidate.Offline2087.Budget
import Candidate.Offline2087.Shift
import Candidate.Offline2087.Grid

namespace Offline2087.Price
open Offline2087.Tail (g q p low high cov rentAt)

/-- Coordinates outside 0,1,2 are never charged. -/
abbrev Vector3 := Nat → Rat
abbrev Column := Nat → Location
def sum3 (X : Vector3) := X 0 + X 1 + X 2
def values (X : Column) : Vector3 := fun j => (X j).value
def ordered (X : Column) := values X 0 ≤ values X 1 ∧ values X 1 ≤ values X 2
def roll (X : Column) (s : Rat) : Vector3 := fun j => (X j).roll s
def roundCol (X : Column) (s : Rat) : Col :=
  ⟨(X 0).index s,(X 1).index s,(X 2).index s⟩
def realCol (x : Col) : Vector3 := fun j => (x.atJ j:Rat)/30
def xy (X Y : Vector3) (j : Nat) := max (X j) (Y j)
def cuts (X : Column) := [(X 0).off,(X 1).off,(X 2).off]
def Agrees (e : Law) (X : Column) :=
  ∀ j < 3, e.mean (toss (X j).off) = (X j).off
def dPrice (i : Nat) (X : Column) :=
  -(sum3 (fun j => linear (rate i j) (X j).idx (X j).off))/10000000000
def tabPrice (i : Nat) (x : Col) := -(charge i x:Rat)/10000000000
def discount (i mode : Nat) := (priceFactor i mode:Rat)/10000000000

theorem discount_range (i mode : Nat) : 0 < discount i mode ∧ discount i mode ≤ high := by
  unfold discount priceFactor
  split <;> decide +kernel

theorem common (X Y : Column) : ∃ e : Law, Agrees e X ∧ Agrees e Y := by
  let l := cuts X ++ cuts Y
  have hZ (Z : Column) (in₀ : ∀ x ∈ cuts Z, x ∈ l) : Agrees (shift l) Z := by
    intro j hj
    apply shift_exact l _ (Z j).nn (Z j).hi
    apply in₀
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [cuts]
  exact ⟨shift l,hZ X (fun _ h => List.mem_append.mpr (.inl h)),
    hZ Y (fun _ h => List.mem_append.mpr (.inr h))⟩

theorem roundCol_legal {X : Column} (h : ordered X) (s : Rat) : (roundCol X s).legal :=
  ⟨Location.index_mono h.1 s, Location.index_mono h.2 s,(X 2).index_le s⟩

theorem roll_eq (X : Column) (s : Rat) (j : Nat) (hj : j < 3) :
    realCol (roundCol X s) j = roll X s j := by
  have : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

theorem value_unit (X : Column) (j : Nat) : 0 ≤ values X j ∧ values X j ≤ 1 := by
  have a := (X j).nn
  have b := (X j).hi
  have l := Rat.natCast_nonneg (a:=(X j).idx)
  have m : ((X j).idx:Rat) ≤ 29 := by
    have := Rat.natCast_le_natCast.mpr (show (X j).idx ≤ 29 from Nat.le_of_lt_succ (X j).lt)
    rwa [Rat.natCast_ofNat] at this
  unfold values Location.value
  grind

theorem tab_mean {e : Law} {X : Column} (hx : Agrees e X) (i : Nat) :
    e.mean (fun s => tabPrice i (roundCol X s)) = dPrice i X := by
  let a := fun j s => (rate i j ((X j).index s):Rat)
  have k (j : Nat) (hj : j<3) : e.mean (a j) = linear (rate i j) (X j).idx (X j).off :=
    (X j).price_average _ (hx _ hj) _
  have p (s : Rat) : tabPrice i (roundCol X s) =
      (-1/10000000000)*(a 0 s+a 1 s+a 2 s) := by
    simp only [tabPrice,charge,roundCol,Rat.natCast_add,a];grind
  rw [e.same p,e.scale,e.add,e.add,k 0 (by decide),k 1 (by decide),k 2 (by decide)]
  unfold dPrice sum3;grind

theorem charge_def (X : Column) (i : Nat) :
    dPrice i X =
      sum3 (fun j => if j<i then (X j).late j else (X j).early j) := by
  have eq (j : Nat) : (if j<i then (X j).late j else (X j).early j) =
      -linear (rate i j) (X j).idx (X j).off/10000000000 := by
    unfold rate Location.late Location.early
    split <;> rfl
  simp only [dPrice,sum3,eq];grind

theorem max_select (X Y : Column) (j : Nat) :
    ∃ v : Location, v.value = xy (values X) (values Y) j ∧
      (∀ s, v.roll s = xy (roll X s) (roll Y s) j) ∧ (v=X j ∨ v=Y j) := by
  unfold values xy roll
  by_cases h : (X j).value ≤ (Y j).value
  · refine ⟨Y j,by grind,fun s => ?_,.inr rfl⟩
    have u := Rat.natCast_le_natCast.mpr (Location.index_mono h s)
    unfold Location.roll;grind
  · refine ⟨X j,by grind,fun s => ?_,.inl rfl⟩
    have u := Rat.natCast_le_natCast.mpr
      (Location.index_mono (show (Y j).value ≤ (X j).value by grind) s)
    unfold Location.roll;grind

/-- A nonincreasing common-shift variable with known mean and diameter. -/
structure Signal (e : Law) (f : Sample) (val w : Rat) : Prop where
  identity : e.mean f = val
  falls : Falling f
  width : Spread f w
  nn : ∀ s, 0 ≤ f s

namespace Signal
variable {e : Law} {f h : Sample} {x y u v c : Rat}

theorem zero (e : Law) : Signal e (fun _ => 0) 0 0 :=
  ⟨e.const _,fun _ _ _ => Rat.le_refl,.constant _,fun _ => Rat.le_refl⟩
theorem scale (a : Signal e f x u) (p : 0 ≤ c) :
    Signal e (fun s => c*f s) (c*x) (c*u) :=
  ⟨by rw [e.scale,a.identity],fun _ _ h =>
    Rat.mul_le_mul_of_nonneg_left (a.falls _ _ h) p,a.width.scale p,
    fun s => Rat.mul_nonneg p (a.nn s)⟩

theorem add (a : Signal e f x u) (b : Signal e h y v) :
    Signal e (fun s => f s+h s) (x+y) (u+v) :=
  ⟨by rw [e.add,a.identity,b.identity],fun s t l => by
    have := a.falls s t l; have := b.falls s t l;grind, a.width.add b.width,
    fun s => Rat.add_nonneg (a.nn s) (b.nn s)⟩

theorem ofRoll {X : Column} (h : Agrees e X) (j : Nat) (hj : j < 3) :
    Signal e (fun s => roll X s j) (values X j) (1/30) :=
  ⟨(X j).roll_average e (h j hj),(X j).roll_falls,(X j).roll_width,
    fun s => ((X j).roll_unit s).1⟩

theorem ofMax {X Y : Column} (h : Agrees e X) (k : Agrees e Y) (j : Nat) (hj : j < 3) :
    Signal e (fun s => xy (roll X s) (roll Y s) j) (xy (values X) (values Y) j) (1/30) := by
  obtain ⟨v,m,eq,tag⟩ := max_select X Y j
  rw [←funext eq,←m]
  rcases tag with rfl|rfl
  · exact ofRoll h _ hj
  · exact ofRoll k _ hj

theorem sum {f : Rat → Vector3} {x u : Vector3}
    (h : ∀ j < 3, Signal e (fun s => f s j) (x j) (u j)) :
    Signal e (fun s => sum3 (f s)) (sum3 x) (sum3 u) :=
  ((h 0 (by decide)).add (h 1 (by decide))).add (h 2 (by decide))

end Signal
end Offline2087.Price
