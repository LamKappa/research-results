import RealT4.Schedule

noncomputable section
namespace RealT4.Schedule
open RealT4.Circuit RealT4.Machine RealT4.Scale RealT4.Probability

/-- Generous deterministic budget on the size-dependent header. -/
theorem header_cost (n : ℕ) :
    (header n).cost ≤ 101+60*n ∧ (header n).heap.next ≤ 101+60*n := by
  have h := header_ok n
  have h₁ := h.ticks
  have h₂ := h.grow.2.1
  change _ ≤ 0+(1+allowance n) at h₂
  unfold allowance at *
  omega

theorem tape_cells {n : ℕ} {s : Random.Tape} (hs : s ∈ choices n) :
    cells s=1+R n*(2+2*H n) := by
  obtain ⟨hl,hw⟩ := all_paths.mp hs
  have h : ∀ w ∈ s, cells w=1+H n*(1+1) := by
    intro w he
    rw [cells_list _ (c:=1) (by intros; simp),hw _ he]
  rw [cells_list s h, hl];ring

theorem triple_cells {n : ℕ} {x : Triple} (hx : Within n x) : cells x ≤ 5+6*n := by
  have lengths : ∀ x : List ℝ, cells x = 1+x.length*(1+1) :=
    fun y => cells_list y (by intros; simp)
  simp only [cells_pair,lengths]
  unfold Within at hx
  omega

theorem init_price {n v : ℕ} {s : Random.Tape} {Y : Type} [Fmt Y]
    {y : Y} (hc : cells y ≤ 5+6*n) (hs : s ∈ choices n) (hv : n ≤ v) :
    prepareCost n + cells (H n,y,s) ≤ bill (H n) v 16 := by
  have hstep := (header_cost n).1
  have ht : 2000 ≤ slow (H n) 12 := by
    apply le_trans (by decide : 2000 ≤ (2:ℕ)^12)
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hb : 2000*((H n+1)*(H n+1)) ≤ slow (H n) 16 := s_mul ht (s_mul (h_slow _) (h_slow _))
  apply le_trans _ (Nat.mul_le_mul_left (v+1) hb)
  rw [prepareCost,height_eq,count_eq,cells_pair,cells_nat,cells_pair,tape_cells hs]
  unfold R Random.rounds
  nlinarith [Nat.zero_le (v*(H n)^2)]

/-- A word and pointer bound for the run. One more bit may be used for sign.
The store consists of a constant number of parallel banks. -/
def wordCap (n k : ℕ) := 2^((bits n+1)*k)

theorem words_bound (n k : ℕ) : words (H n) k ≤ wordCap n (8*k) := by
  apply Nat.pow_le_pow_right (by decide)
  have he : H n+1 ≤ (bits n+1)*8 := by
    have h : H n ≤ bits n+6 := height_short _
    omega
  exact (Nat.mul_le_mul_right k he).trans_eq (Nat.mul_assoc _ _ _)

theorem header_fit (n : ℕ) : limit n ≤ wordCap n (8*12) := by
  apply le_trans _ (words_bound n 12)
  have hs := size_fit n
  have hn : n+1 ≤ words (H n) 1 := le_trans hs (size_short _)
  have hp : 512 ≤ words (H n) 11 := le_trans (by decide : 512 ≤ (2:ℕ)^11)
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  exact w_mul hp hn

theorem cost_address {n v k m : ℕ} (hv : v ≤ words (H n) m) :
    bill (H n) v k ≤ wordCap n (8*(m+1+k)) := by
  have hs := w_sum hv (le_refl (words (H n) 0))
  rw [words_zero] at hs
  exact (w_mul hs (slow_words _ _)).trans (words_bound _ _)

def physical [Fmt X] [Fmt Y] (prog : Code (ℕ × X × Random.Tape) Y)
    (n : ℕ) (x : X) (s : Random.Tape) := Phys.start prog (heightOut n,x,s)
def time [Fmt X] [Fmt Y] (prog : Code (ℕ × X × Random.Tape) Y)
    (n : ℕ) (x : X) (s : Random.Tape) := prepareCost n+(physical prog n x s).cost

/-- Every tape, including rejected samples and those triggering cleanup. -/
theorem body [Fmt X] [Fmt Y] {n v k : ℕ} {s : Random.Tape} {x : X} {y : Y}
    {prog : Code (ℕ × X × Random.Tape) Y}
    (hc : cells x ≤ 5+6*n) (hx : InputOK (words (H n) 1) x)
    (hs : s ∈ choices n) (hv : n ≤ v)
    (h : Runs (words (H n) k) prog (H n,x,s) y (bill (H n) v k)) :
    let o := physical prog n x s
    At o.heap o.ptr (pack y) ∧ Sound (words (H n) (k+1)) o.heap ∧
      o.heap.next ≤ bill (H n) v (16+k+1) ∧
      time prog n x s ≤ bill (H n) v (16+k+1) := by
  have hi : InputOK (words (H n) 1) (H n,x,s) :=
    ⟨(Nat.le_succ _).trans (h_word _),hx,Random.tape_small _ _⟩
  have hw := h.widen (words_mono _ (Nat.le_succ k))
  have he := Phys.from_empty hw (input_mono hi (words_mono _ (Nat.le_add_left _ k)))
  have tt := he.ticks
  have ht := he.grow.2.1
  have hf := b_sum (init_price hc hs hv) (le_refl (bill (H n) v k))
  dsimp only [time,physical]
  rw [height_eq]
  refine ⟨he.resultAt,he.sound,?_,?_⟩
  · change _ ≤ 0 + (cells (H n,x,s)+bill (H n) v k) at ht
    omega
  · change _ ≤ cells (H n,x,s)+bill (H n) v k at tt
    omega

end RealT4.Schedule
