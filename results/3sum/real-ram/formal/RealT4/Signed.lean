import RealT4.Digits

/-! Signed digits and explicitly iterated multiplication by a short word. -/
noncomputable section
namespace RealT4

/-- The parameter k is a bound on the number of source bits. -/
def scale : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | k+1, n, x =>
    let y := scale k (n/2) (x+x)
    if n%2 = 0 then y else y+x

theorem scale_spec (k n : ℕ) (x : ℝ) (h : n < 2^k) :
    scale k n x = (n:ℝ) * x := by
  induction k generalizing n x with
  | zero =>
    simp only [pow_zero] at h
    simp [show n=0 by omega, scale]
  | succ k ih =>
    rw [pow_succ] at h
    rw [scale, ih _ _ (by omega)]
    split
    · have hh : (n:ℝ) = ↑(n/2:ℕ) * (2:ℝ) := by exact_mod_cast (show n=n/2*2 by omega)
      rw [hh]; ring
    · have hh : (n:ℝ) = ↑(n/2:ℕ) * (2:ℝ) + 1 := by exact_mod_cast (show n=n/2*2+1 by omega)
      rw [hh]; ring

def smul (k : ℕ) (w : ℤ) (x : ℝ) : ℝ :=
  let y := scale k w.natAbs x
  if w < 0 then 0-y else y

theorem smul_spec {k : ℕ} {w : ℤ} (x : ℝ) (h : w.natAbs < 2^k) :
    smul k w x = (w:ℝ) * x := by
  unfold smul
  rw [scale_spec _ _ _ h]
  split
  · have he : (w:ℝ) = -(w.natAbs:ℝ) := by exact_mod_cast (show w=-(w.natAbs:ℤ) by omega)
    rw [he]; ring
  · have he : (w:ℝ) = (w.natAbs:ℝ) := by
      rw [← Int.cast_natCast, show (w.natAbs:ℤ) = w by omega]
    rw [he]

/-- Only the real scale, two short counters and real additions are needed.
The first component is the exclusive high threshold. The second one is the bias. -/
def thresholds (b : ℕ) (δ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (δ,0)
  | l+1 =>
    let p := thresholds b δ l
    let x := sh b p.1
    (x+x, p.2+x)

def shifted (b : ℕ) (ds : List ℤ) : List ℤ :=
  ds.map (fun z => z + ((2^b:ℕ):ℤ))

theorem thresholds_spec (b : ℕ) (δ : ℝ) (ds : List ℤ) :
    (thresholds b δ ds.length).1 = δ * 2^((b+1)*ds.length) ∧
    δ * val (b+1) ds + (thresholds b δ ds.length).2 =
      δ * val (b+1) (shifted b ds) := by
  induction ds with
  | nil => simp [thresholds, shifted, val]
  | cons d ds ih =>
    obtain ⟨hh,he⟩ := ih
    have ls : (shifted b ds).length = ds.length := by simp [shifted]
    rw [List.length_cons, thresholds]
    dsimp only
    rw [sh_spec, hh, Nat.mul_succ, pow_add]
    constructor
    · rw [pow_succ (2:ℝ) b]; ring
    · rw [val, show shifted b (d::ds) = (d+((2^b:ℕ):ℤ)) :: shifted b ds from rfl,
          val, ls, Int.cast_add, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      linarith

def decode (b l : ℕ) (δ Z : ℝ) : List ℤ :=
  let p := thresholds b δ l
  read (b+1) (2^b) p.1 l (Z + p.2)

theorem decode_all {b : ℕ} {δ : ℝ} (hδ : 0 < δ) (ds : List ℤ)
    (bound : ∀ z ∈ ds, z.natAbs < 2^b) :
    decode b ds.length δ (δ * val (b+1) ds) = ds := by
  have hg : good (b+1) (shifted b ds) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    have h := bound z hz
    have e : (2:ℤ)^b = ((2^b:ℕ):ℤ) := by simp
    rw [pow_succ, e]
    omega
  obtain ⟨hh,he⟩ := thresholds_spec b δ ds
  have hs := read_spec (b+1) (2^b) (shifted b ds) hg δ hδ
  have ls : (shifted b ds).length = ds.length := by simp [shifted]
  rw [ls] at hs
  dsimp only [decode]
  rw [hh, he, hs]
  simp [shifted, Function.comp_def]

end RealT4
