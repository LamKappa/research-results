import DD.Early.Identity
namespace DD.Early
open Finset KSum Price Clock Twig Budget
noncomputable section

variable {V ι : Type} [DecidableEq V]

def reduced : BTree V → ℝ → Finset V → ℝ
  | .tip _,_,_ => 0
  | .fork v i a j b,w,S => (Site.mk v i a j b w).after S

def Y (t : BTree V) (w : ℝ) (S : Finset V) := (quote S t w).carry
def hit (t : BTree V) := missed (trigger t)
def nohit (t : BTree V) (S : Finset V) := 1-hit t S
def usable (t : BTree V) (w d : ℝ) (S : Finset V) := max 0 (reduced t w S - d)
def inactive (t : BTree V) (w d : ℝ) (S : Finset V) := nohit t S * usable t w d S

variable {A : World V ι} {t : BTree V} {w : ℝ}
theorem hits (t : BTree V) : trigger t ∈ labels t := by
  cases t with
  | tip => simp [trigger]
  | fork v i a j b =>
    rw [trigger,labels_fork]
    exact mem_union_right _ (World.rep_in j)

theorem hit_law (h : A.Region t) (l : ℝ) : A.mean l (hit t) = p l :=
  missPrice _ (h.sub (hits _)) l

theorem nohit_law (h : A.Region t) (l : ℝ) : A.mean l (nohit t) = q l := by
  unfold nohit;rw [Lin.sub,A.const,hit_law h];rfl

theorem raw_mono (t : BTree V) (w : ℝ) : Monotone (Y t w) :=
  fun _ _ sub => carry_mono sub t w
theorem reduced_mono (t : BTree V) (w : ℝ) : Monotone (reduced t w) := by
  cases t with
  | tip => exact fun _ _ _ => le_rfl
  | fork v i a j b => exact (Site.mk v i a j b w).afterMono

theorem clip_mono (t : BTree V) (w d : ℝ) : Monotone (usable t w d) :=
  fun _ _ sub => max_le_max le_rfl (sub_le_sub_right (reduced_mono t w sub) d)

theorem hit_values (t : BTree V) (S : Finset V) : hit t S = 0 ∨ hit t S = 1 := by
  unfold hit missed;split <;> simp

theorem hit_mono (t : BTree V) : Monotone (hit t) := missed_mono _

theorem reduced_nn (t : BTree V) (w : ℝ) (S : Finset V) : 0 ≤ reduced t w S := by
  cases t
  · exact le_rfl
  · exact le_max_left ..

theorem decomposition (h : A.Region t) (hw : 0 ≤ w) (S) :
    Y t w S = hit t S*slack t w+nohit t S*reduced t w S := by
  cases t with
  | tip v =>
    simp [Y,quote,slack,remain,BTree.near,neg_nonpos.mpr hw,reduced]
  | fork v i a j b =>
    let c := Site.mk v i a j b w
    have ok : c.OK A := ⟨h,hw⟩
    change (quote S c.tree c.w).carry = missed c.second S * slack c.tree c.w +
      (1-missed c.second S)*c.after S
    rw [ok.r_eq,ok.remainder]

theorem clipped (h : A.Region t) (hw : 0 ≤ w) (S : Finset V) (k : hit t S = 1) :
    Y t w S = slack t w := by
  rw [decomposition h hw,nohit,k,sub_self,zero_mul,add_zero,one_mul]

theorem low_branch (h : A.Region t) (hw : 0 ≤ w) (S : Finset V) (k : hit t S = 0) :
    Y t w S = reduced t w S := by
  rw [decomposition h hw,nohit,k,sub_zero,zero_mul,zero_add,one_mul]

theorem trigger_bounds (h : A.Region t) (hw : 0 ≤ w) (S) :
    0 ≤ reduced t w S ∧ reduced t w S ≤ slack t w := by
  refine ⟨reduced_nn ..,?_⟩
  cases t with
  | tip => exact le_max_left ..
  | fork v i a j b =>
    let c := Site.mk v i a j b w
    have ok : c.OK A := ⟨h,hw⟩
    change c.after S ≤ slack c.tree c.w
    rw [ok.r_eq,Site.rho]
    apply max_le (sub_nonneg.mpr (min_le_right ..))
    exact sub_le_sub_right ((ok.limited_range S).2.trans (min_le_left ..)) _

theorem nohit_nn (t : BTree V) (S) : 0 ≤ nohit t S := by
  rw [nohit];rcases hit_values t S with h|h <;> simp [h]
theorem inactive_nn (t : BTree V) (w d : ℝ) (S) : 0 ≤ inactive t w d S :=
  mul_nonneg (nohit_nn ..) (le_max_left ..)
end
end DD.Early
