import DD.Tile.Begin
/-! The nonuniform strict margin on the chain. The two norms that share
the aperture weights use a triangle inequality over that one common lift. -/
namespace DD.Tile.Signal
open Kind Term Page
noncomputable section
variable {s : ℕ → ℝ} {b : Geo} {a : Job} {f : Bool}

namespace State
variable (h : State a b f s)
include h

theorem xz :
    |b.x-2*b.z| ≤ eval s ((first a).mult (fun v => |(3*v.1-1)/2|)) := by
  apply Pane.Stamped.abs (f := fun n => (3*n.1-1)/2) h.root
  have z := (((Lanes.rise h.root).scale 3).sub (Lanes.mass h.root)).scale (1/2)
  have r : ((1/2:ℚ):ℝ)*(((3:ℚ):ℝ)*b.r - b.t) = b.x-2*b.z := by
    rw [Geo.r,Geo.t];push_cast;ring
  rw [r] at z
  simpa only [one_div,inv_mul_eq_div] using z

theorem qz :
    |b.q-b.z| ≤ eval s ((first a).mult (fun v => |v.2-(1-v.1)/2|)) := by
  apply Pane.Stamped.abs (f := fun n => n.2-(1-n.1)/2) h.root
  have z := (Lanes.gap h.root).sub (((Lanes.mass h.root).sub (Lanes.rise h.root)).scale (1/2))
  have r : ((1/2:ℚ):ℝ)*(b.t-b.r) = b.z := by
    rw [Geo.r,Geo.t];push_cast;ring
  rw [r] at z
  simpa only [one_div,inv_mul_eq_div] using z

theorem spread_live (mono : a.unary) (m : b.Legal) : (specialRows a).Live s := by
  rw [specialRows,put_live]
  intro _
  have g : b.g ≤ b.y := sub_le_self _ m.x0
  have z := m.zx.trans m.xy
  have en (a b : ℝ) : |a-b| = max (a-b) (b-a) := by
    rcases le_total b a with h|h
    · rw [abs_of_nonneg (by linarith),max_eq_left (by linarith)]
    · rw [abs_of_nonpos (by linarith),max_eq_right (by linarith),neg_sub]
  simp only [join_live,cap_live,h.m29 mono,h.m30 mono,h.m31 mono,h.m32 mono,
    ev_sub,ev_scale,h.xE,h.yE,h.zE,h.vE,h.qE,h.toRead.eg]
  push_cast
  exact ⟨⟨⟨⟨en _ _,h.xz⟩,⟨en _ _,abs_le.mpr ⟨by linarith [m.g0],by linarith [m.z0]⟩⟩⟩,
    ⟨en _ _,abs_le.mpr ⟨by linarith [m.v0],by linarith [m.z0,m.vy]⟩⟩⟩,en _ _,h.qz⟩

theorem spread_out (mono : a.unary) : (spread a).eval s = a.shapeError b := by
  rw [spread,Job.shapeError]
  split
  · simp only [ev_scale,ev_add,h.m29 mono,h.m30 mono,h.m31 mono,h.m32 mono];push_cast;ring
  · exact h.yE

end State
end
end DD.Tile.Signal
