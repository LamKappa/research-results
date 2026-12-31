import DD.Scale.Offsets
import DD.Scale.Row
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Network V E} {w : E → ℚ} {es : List E} {vs T : List V}
  {N W d : ℕ} {F P : Finset E}
  {buy : Engine V (Edge V E)} {α : ℝ}

def strip (buy : Engine V (Edge V E)) (G : Network V E) (w : E → ℚ) (vs : List V)
    (es : List E) (T : List V) (N W d j : ℕ) :=
  let i := atIndex W d j
  let k := atIndex W d (j+1)
  row buy G w vs es T (classes G w es T N W i) (classes G w es T N W k) (price N W k)

def steps (buy : Engine V (Edge V E)) (G : Network V E) (w : E → ℚ) (vs : List V)
    (es : List E) (T : List V) (N W d : ℕ) : ℕ → Finset E
  | 0 => floorSet w es
  | j+1 => steps buy G w vs es T N W d j ∪ strip buy G w vs es T N W d j

def bank (G : Network V E) (w : E → ℚ) (es : List E) (T : List V) (F : Finset E)
    (N W i : ℕ) :=
  capital G (fee w) T.toFinset F (price N W i) (classes G w es T N W i)

theorem merge_rows (m : Good buy (2^W) α) (a : 0 ≤ α)
    (v : ∀ i, i ∈ vs) (e : ∀ i, i ∈ es) (p : Fits w es N)
    (F : Finset E) (n : T.toFinset.Nonempty) (z : d < W) (j : ℕ) :
    let Q := steps buy G w vs es T N W d j
    let i := atIndex W d j
    Closed G (classes G w es T N W i) Q ∧
      bill (fee w) Q ≤ α*(bank G w es T F N W i + exposure G w F T N W d j) := by
  have W0 := Nat.zero_lt_of_lt z
  have sub : F ⊆ es.toFinset := fun i _ => List.mem_toFinset.mpr (e i)
  have wc := nn p.price_nonneg
  let J := atIndex W d
  let v0 := classes G w es T N W
  induction j with
  | zero =>
    refine ⟨ground p z G T,?_⟩
    have h := floor_price wc sub (positive N W (J 0)).le
      (full_class p G T W (J 0)) (sub_class p.price_nonneg G T F N W (J 0))
    change bill (fee w) (floorSet w es) ≤ _
    rw [floor0]
    refine mul_nonneg a ?_
    rw [exposure,sum_range_succ,sum_range_zero,zero_add]
    exact neg_le_iff_add_nonneg.mp h
  | succ j ih =>
    let i := J j
    let k := J (j+1)
    have bi : Band G (fee w) es.toFinset T.toFinset (v0 i) (v0 k)
        (price N W i) (price N W k) :=
      ⟨wc,(positive ..).le,growth N W d j W0,full_class p ..,full_class p ..⟩
    have q := sub_class p.price_nonneg G T F N W k
    have ratio : (price N W k:ℝ) ≤ ((2^W:ℕ):ℝ)*price N W i := by
      rw [show k = i+W from next W d j,jump]
      push_cast;exact le_rfl
    have step := row_step m a bi (positive ..) ratio q v e n ih.1
    refine ⟨step.1,?_⟩
    apply step.2.trans
    have eq : exposure G w F T N W d (j+1) =
        exposure G w F T N W d j + term G w F T N W k := by
      rw [exposure,sum_range_succ];rfl
    have old : bill (fee w) (steps buy G w vs es T N W d j) ≤
        α*(bank G w es T F N W i + exposure G w F T N W d j) := ih.2
    change _ ≤ α*(bank G w es T F N W k + exposure G w F T N W d (j+1))
    apply le_trans (add_le_add old le_rfl)
    rw [eq,term,bank,bank]
    unfold v0
    exact le_of_eq (by ring)

def variant (buy : Engine V (Edge V E)) (G : Network V E) (w : E → ℚ) (vs : List V)
    (es : List E) (T : List V) (N W d : ℕ) :=
  steps buy G w vs es T N W d (height N W)

theorem one_offset (m : Good buy (2^W) α) (a : 0 ≤ α)
    (v : ∀ i, i ∈ vs) (e : ∀ i, i ∈ es) (p : Fits w es N)
    (F : Finset E) (s : spans G F T.toFinset) (n : T.toFinset.Nonempty) (z : d < W) :
    let Q := variant buy G w vs es T N W d
    spans G Q T.toFinset ∧
      bill (fee w) Q ≤ α*(bill (fee w) F + exposure G w F T N W d (height N W)) := by
  obtain ⟨r,h⟩ := merge_rows (G:=G) (T:=T) m a v e p F n z (height N W)
  exact ⟨finish p s e (Nat.zero_lt_of_lt z) r,h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (roof_price (nn p.price_nonneg) n (positive ..).le _) le_rfl) a)⟩
end
end DD.Scale
