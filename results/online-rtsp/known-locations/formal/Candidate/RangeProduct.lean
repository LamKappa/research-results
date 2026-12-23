import Candidate.RoundedBand
namespace OnlineRTSP.Enclose
variable {i j l h : Int} {a b c x y u v z p q : Rat}

variable {f g t : Band}


def Band.product (f g : Band) : Band :=
  let a := f.lo*g.lo
  let b := f.lo*g.hi
  let c := f.hi*g.lo
  let d := f.hi*g.hi
  ⟨roundLo (min (min a b) (min c d)) quantum,
   roundHi (max (max a b) (max c d)) quantum⟩

theorem down_mono (m : i ≤ j) : roundLo i quantum ≤ roundLo j quantum :=
  Int.ediv_le_ediv q_positive m

theorem up_mono (m : i ≤ j) : roundHi i quantum ≤ roundHi j quantum := by
  have w := down_mono (show -j ≤ -i by omega)
  unfold roundHi;unfold roundLo at w;omega

theorem product_point {i j : Int} (l : f.lo ≤ roundLo (i*j) quantum)
    (h : roundHi (i*j) quantum ≤ f.hi) : f.good (read i*read j) :=
  ⟨Rat.le_trans (read_mono.mpr l) (lower_product ..),
    Rat.le_trans (upper_product ..) (read_mono.mpr h)⟩

theorem mul_by {p : Rat} (e : f.good x) (a : t.good (read f.lo*p)) (b : t.good (read f.hi*p)) :
    t.good (x*p) := by
  unfold Band.good at *
  by_cases pm : 0 ≤ p
  · exact ⟨Rat.le_trans a.1 (Rat.mul_le_mul_of_nonneg_right e.1 pm),
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right e.2 pm) b.2⟩
  · have u := Rat.mul_le_mul_of_nonneg_right e.1 (show 0 ≤ -p by grind)
    have k := Rat.mul_le_mul_of_nonneg_right e.2 (show 0 ≤ -p by grind)
    grind

theorem Band.good.mul (u : f.good x) (v : g.good y) : (f.product g).good (x*y) := by
  have t (a b : Int) (l : a=f.lo ∨ a=f.hi) (r : b=g.lo ∨ b=g.hi) :
      (f.product g).good (read a*read b) := by
    apply product_point
    · apply down_mono
      rcases l with rfl|rfl <;> rcases r with rfl|rfl <;> omega
    · apply up_mono
      rcases l with rfl|rfl <;> rcases r with rfl|rfl <;> omega
  rw [Rat.mul_comm]
  apply mul_by v
  · rw [Rat.mul_comm]
    exact mul_by u (t _ _ (.inl rfl) (.inl rfl)) (t _ _ (.inr rfl) (.inl rfl))
  · rw [Rat.mul_comm]
    exact mul_by u (t _ _ (.inl rfl) (.inr rfl)) (t _ _ (.inr rfl) (.inr rfl))

def Band.quotient (f g : Band) : Band :=
  ⟨roundLo (f.lo*quantum) (if f.lo<0 then g.lo else g.hi),
   roundHi (f.hi*quantum) (if 0<f.hi then g.lo else g.hi)⟩

theorem divLow (m : g.good y) (p : 0 < g.lo) (i : Int) :
    read (roundLo (i*quantum) (if i<0 then g.lo else g.hi))*y ≤ read i := by
  let j := if i<0 then g.lo else g.hi
  have h := m.ordered
  have pos : 0<j := by unfold j;split <;> omega
  have v := lower_div i pos
  have a := positive pos
  have b := m.pos (decide_eq_true p)
  let z := read (roundLo (i*quantum) j)
  change z*y ≤ read i
  change z*read j ≤ read i at v
  have w := m.1;have u := m.2
  by_cases nz : z ≤ 0
  · have e : read j ≤ y ∨ 0 ≤ read i := by
      unfold j;split
      · exact .inl w
      · exact .inr (by rw [←read_zero];exact read_mono.mpr (by omega))
    rcases e with l|l
    · have := Rat.mul_le_mul_of_nonneg_left l (show 0 ≤ -z by grind);grind
    · have := Rat.mul_le_mul_of_nonneg_right nz (Rat.le_of_lt b);grind
  · have e : 0 ≤ read i := Rat.le_trans (Rat.mul_nonneg (by grind) (Rat.le_of_lt a)) v
    have iz := read_mono.mp (show read 0 ≤ read i by rw [read_zero];exact e)
    have le : y ≤ read j := by rw [show j=g.hi by unfold j;split <;> omega];exact u
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left le (by grind)) v

end OnlineRTSP.Enclose
