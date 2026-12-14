import ST.Unit
/-! Uniform one-sided bounds, level by level beyond the tabulated
region. It suffices to bound a possible tax increase by a single gap. -/
namespace ST.Local

variable {h : ℕ}

theorem offer_step (i k s : ℕ) (hh : 12≤h) (hk : k≤3) :
    offer k i h s ≤ offer k i (h+1) s + 2/156 := by
  have hm := mean_inc hh hk
  have ho (i : ℕ) : original k i (h+1) s ≤ original k i h s := by
    simp only [original,show h+1≠1 by omega,show h≠1 by omega,ite_false]
    split
    · exact hm_inc_le hh _
    split
    · exact inv_le (by omega) (by omega)
    exact le_rfl
  have hs (i : ℕ) : star k i (h+1) s ≤ star k i h s := by
    simp only [star,show h+1≠1 by omega,show h≠1 by omega,ite_false]
    split
    · exact hm_inc_le hh (k+1)
    exact le_rfl
  unfold offer
  split
  · linarith [ho i]
  linarith [hs (2*(i-8))]

theorem fee_step (i d s : ℕ) (hh : 12≤h) : fee i d (h+1) s ≤ fee i d h s + 1/156 := by
  simp only [fee,show 2≤h+1 by omega,show 2≤h by omega,true_and]
  split
  · have t := tax_step_le d h (by omega)
    have z := inv_change (k:=1) hh
    rw [gap_next] at t
    norm_num at z; linarith
  norm_num

theorem ga_step (i s : ℕ) (hh : 12≤h) : ga i h s ≤ ga i (h+1) s + 2/156 := by
  simp only [ga,show 2≤h+1 by omega,show 2≤h by omega,true_and]
  split
  · linarith [gap_tiny (show 12≤h+1 by omega),gap_nn (show 2≤h+1+1 by omega)]
  norm_num

theorem gr_step (i s : ℕ) (hh : 12≤h) : gr i h s ≤ gr i (h+1) s + 2/156 := by
  simp only [gr,show 2≤h+1 by omega,show 2≤h by omega,true_and]
  split
  · linarith [gap_tiny hh,gap_nn (show 2≤h+1 by omega)]
  norm_num

theorem slide_step (i s : ℕ) (hh : 12≤h) : slide i h s ≤ slide i (h+1) s + 2/156 := by
  simp only [slide,show h+1≠1 by omega,show h≠1 by omega,ite_false,
    max_eq_right (show 3≤h by omega),max_eq_right (show 3≤h+1 by omega)]
  split
  · have t := gap_tiny (show 12 ≤ h+1 by omega)
    rw [gap_next] at t
    linarith
  split
  · linarith [inv_le (m:=h+1) (n:=h) (by omega) (by omega)]
  norm_num

theorem deep_step (x s : ℕ) (hh : 12≤h) :
    deep x h s h ≤ deep x (h+1) s (h+1) + 2/156 := by
  simp only [deep,show 2≤h+1 by omega,show 2≤h by omega,true_and]
  split
  · have t := gap_tiny (show 12 ≤ h+1 by omega)
    rw [gap_next] at t
    linarith
  norm_num

theorem deep_prev (x s : ℕ) (hh : 12≤h) :
    deep x h s (h-1) ≤ deep x (h+1) s (h+1-1) + 2/156 := by
  simp only [deep,show 2≤h+1 by omega,show 2≤h by omega,true_and,Nat.add_sub_cancel]
  split
  · have t := gap_tiny hh
    rw [gap] at t
    linarith
  norm_num

theorem deep_fixed (x s u : ℕ) (hh : 12≤h) (hu : u<4) :
    deep x h s (min (u+1) (h-1)) = deep x (h+1) s (min (u+1) (h+1-1)) := by
  simp only [deep,show 2≤h+1 by omega,show 2≤h by omega,true_and,
    min_eq_left (show u+1≤h-1 by omega),min_eq_left (show u+1≤h+1-1 by omega)]

def numer (i u v m h s : ℕ) : ℚ :=
  match m with
    | 0 => ga i h s
    | 1 => slide i h s
    | 2 => mTerm i u h s
    | 3 => nTerm i v h s + gr i h s
    | 4 => nTerm i v h s
    | _ => altTerm i v h s

theorem numer_step (i s u v m : ℕ) (hh : 12≤h) (hu : u<4) (hv : v<4) :
    numer i u v m h s ≤ numer i u v m (h+1) s + 4/156 := by
  have r : root i h s = root i (h+1) s := by
    simp only [root,show h≠1 by omega,show h+1≠1 by omega,ite_false]
  have n : nTerm i v h s ≤ nTerm i v (h+1) s + 2/156 := by
    unfold nTerm
    rw [r,deep_fixed _ _ _ hh hv]
    linarith [deep_step (fstArm i) s hh]
  unfold numer
  split
  · linarith [ga_step i s hh]
  · linarith [slide_step i s hh]
  · unfold mTerm
    rw [r,deep_fixed _ _ _ hh hu]
    linarith [deep_prev (sndArm i) s hh]
  · linarith [gr_step i s hh]
  · linarith
  unfold altTerm
  rw [deep_fixed _ _ _ hh hv]
  linarith [ga_step i s hh,deep_prev (sndArm i) s hh]

theorem piece_eq (i u v m h s : ℕ) :
    piece i u v m h s = (numer i u v m h s - fee i (3+u+v) h s) /
      (↑(3+u+v+(if m = 1 then 1 else 0):ℕ) : ℚ) := by
  unfold piece numer
  rfl

theorem piece_step (i s u v m : ℕ) (hh : 12≤h) (hu : u<4) (hv : v<4) :
    piece i u v m h s ≤ piece i u v m (h+1) s + 2/156 := by
  rw [piece_eq,piece_eq,← sub_le_iff_le_add',← sub_div]
  let w := 3+u+v+(if m = 1 then 1 else 0)
  have wt : (3:ℚ) ≤ ↑w := by exact_mod_cast (show 3 ≤ w by unfold w;omega)
  apply (div_le_iff₀ (by linarith : (0:ℚ) < ↑w)).mpr
  linarith [numer_step i s u v m hh hu hv,fee_step i (3+u+v) s hh]

theorem action_step {i : ℕ} (hi : i<128) (m s : ℕ) (hh : 12≤h) :
    action i m h s ≤ action i m (h+1) s + 4/156 := by
  unfold action
  linarith [offer_step (i%8) 1 s hh (by decide),
    piece_step (i%8) s (i/32) (i/8%4) m hh (by omega) (by omega)]
end ST.Local
