import DD.Tile.Corner
namespace DD.Tile.Signal
open Kind Term Page
noncomputable section

variable {s : ℕ → ℝ} {b : Geo} {a : Job} {f : Bool}

theorem pushed_bounds {w h : ℝ} (n : ℕ) (w0 : 0 ≤ w) (h0 : 0 ≤ h) :
    0 ≤ Job.pushed n w h ∧ Job.pushed n w h ≤ w+h := by
  unfold Job.pushed;split <;> constructor <;> linarith

theorem late_nn (n : ℕ) {h : ℝ} (h0 : 0 ≤ h) : 0 ≤ Job.endAt n h :=
  mul_nonneg (by split <;> norm_num) h0

theorem extra_delay {c d : ℝ} {u v : Term} (i : ℕ)
    (e : eval s u = c) (h : eval s v = d) :
    eval s (withDelay i u v) = Job.pushed i c d := by
  rw [withDelay,Job.pushed,ev_add,e]
  split
  · rw [ev_scale,h];push_cast;ring
  · rfl

theorem extra_time {c : ℝ} {u : Term} (i : ℕ) (e : eval s u = c) :
    eval s (delay i u) = Job.endAt i c := by
  rw [delay,Job.endAt,ev_scale,e]
  split <;> push_cast <;> rfl

namespace State
variable (h : State a b f s)
include h

theorem area (u : ¬a.unary) : eval s (widthPair a) = a.area b := by
  simp only [widthPair,ev_add,eval_ite,h.d40 u,h.d41 u,ev_zero,Job.area]

theorem pair_live (m : Twin a b) : (pairCharges a).Live s := by
  have k := m.toMeasured.toLegal
  obtain ⟨l0,lw⟩ := pushed_bounds a.left k.w0 k.G0
  obtain ⟨_,wr⟩ := pushed_bounds a.right k.W0 k.H0
  have ub : max (Job.pushed a.left b.w b.G) (Job.pushed a.right b.W b.H) ≤ b.y := by
    unfold Geo.G at lw ⊢
    unfold Geo.H at wr ⊢
    exact max_le (by linarith [m.xy]) (by linarith)
  have av : a.available b ≤ b.x :=
    sub_le_self _ (l0.trans (le_max_left ..))
  have l := late_nn a.left k.G0
  have r := late_nn a.right k.H0
  have by0 : 0 ≤ a.area b := by
    unfold Job.area
    exact add_nonneg (by split;exact le_max_left ..;exact le_rfl) (by split;exact le_max_left ..;exact le_rfl)
  rw [pairCharges,put_live];intro _
  simp only [join_live,put_live,cap_live,pos_live,small_live,ev_sub,ev_add,h.d39 m.dual,
    h.d40 m.dual,h.d41 m.dual,h.d42 m.dual,h.xE,h.yE,h.oE,h.toRead.eg,ev_scale,
    h.area m.dual,extra_delay a.left h.toRead.ew h.toRead.eG,
    extra_delay a.right h.toRead.eW h.toRead.eH,extra_time a.left h.toRead.eG,
    extra_time a.right h.toRead.eH]
  rw [show ((3/5*cE:ℚ):ℝ) = 3/5*Price.E by
    push_cast;rw [show (cE:ℝ) = Price.E from change_units.2.2.2.2.2.1]]
  push_cast
  have nn : 0 ≤ min ((13/2000:ℝ)*a.area b) (3/5*Price.E*b.o) :=
    le_min (mul_nonneg (by norm_num) by0)
      (mul_nonneg (mul_nonneg (by norm_num) (Price.early.1.trans
        (Price.early.2.1.trans Price.early.2.2.1)).le) k.o0)
  have left : max 0 (a.available b - Job.endAt a.left b.G) ≤ b.x :=
    max_le k.x0 (by linarith)
  have gy : b.x+b.g = b.y := by unfold Geo.g;ring
  have right : max 0 (a.available b+b.g-Job.endAt a.right b.H) ≤ b.y :=
    max_le k.y0 (by linarith)
  unfold Job.available at left right ⊢
  simp only [nn,ub,left,right,and_self,implies_true]

theorem all_live (m : Twin a b) : (twins a).Live s := by
  rw [twins,join_live,join_live,join_live,join_live,join_live,join_live,join_live,join_live]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h.common_live m.toMeasured,h.ways_live m⟩,h.low_live m⟩,
    h.multi_live m⟩,h.clip_live m⟩,h.transfer_live m⟩,h.pair_live m⟩,
    h.arm_live m false⟩,h.arm_live m true⟩
end State
end
end DD.Tile.Signal
