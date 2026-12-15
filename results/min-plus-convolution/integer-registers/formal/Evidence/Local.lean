import Evidence.ControlBatch
import Evidence.OnePrime

/-! Statements in the notation of the two reduction lemmas. -/
namespace MinPlus
open Diag RealT4
noncomputable section

/-- Lemma 1 permits any maximizing choice, independently of the
particular four-way priority used by the program. -/
theorem survivors {U V : ℕ → ℕ} {b p i t : ℕ}
    (hp : Best U V b (t+1) p) (hi : i<b)
    (eq : score U V (t+1) i = score U V (t+1) p)
    (maximal : ∀ j, j<b → score U V (t+1) j = score U V (t+1) p →
      U j / 2^t % 2 + V j / 2^t % 2 ≤ U i / 2^t % 2 + V i / 2^t % 2) :
    Best U V b t i := by
  refine ⟨hi, fun j hj => ?_⟩
  have he := hp.2 j hj
  rw [refine_score,refine_score U V t i]
  by_cases h : score U V (t+1) j = score U V (t+1) p
  · have := maximal _ hj h; omega
  · omega

set_option maxHeartbeats 800000 in
/-- Lemma 2. The three tables are produced by the charged tape
operations. The cost of reading the resulting answers is included
separately in Control.batch_run. -/
theorem tables {f : Frame} {P C : Frame.Anchors} {Z : Frame.Choices}
    (hf : f.Good) (hs : f.Safe P Z C) {s h : ℕ} (ht : s ≤ f.w) (hh : h ≤ f.d) :
    let a := Control.rectangle (Control.unit f) f.N f.b (Control.leftCell f s h)
    let b := Control.rectangle (Control.unit f) (2*f.N) (2*f.b) (Control.rightCell f s)
    let q := Control.walk (Control.unit f) f.n (Control.request f P Z C)
    a.val = f.lefts s h ∧ b.val = f.rights s ∧ q.val = f.requests P Z C ∧
    a.val.length = f.n ∧ b.val.length = 4*f.n ∧ q.val.length = f.n ∧
    a.cost+b.cost+q.cost ≤ 33*Control.sweep f := by
  intro a b q
  have e : a.val = f.lefts s h := by simp only [a,Control.rect_val,Control.left_value,Frame.lefts]
  have j : b.val = f.rights s := by simp only [b,Control.rect_val,Control.right_value,Frame.rights]
  have k : q.val = f.requests P Z C := by simp only [q,Control.walk_val,Control.request_value,Frame.requests]
  have h₁ : a.cost ≤ 6*Control.sweep f := by
    rw [Control.sweep,← Nat.mul_assoc]
    exact Control.rect_cost (fun _ hl _ hi => Control.left_cost hf ht hh hl hi) f.np f.bp
  have h₂ : b.cost ≤ 24*Control.sweep f := by
    rw [show 24*Control.sweep f=6*(2*f.N*(2*f.b))*Control.unit f by
      unfold Control.sweep Frame.n; ring]
    exact Control.rect_cost (fun _ hq _ hr => Control.right_cost hf ht hq hr)
      (by have := f.np; omega) (by have := f.bp; omega)
  have h₃ : q.cost ≤ 3*Control.sweep f := by
    apply (Control.walk_cost (u:=Control.unit f) (n:=f.n) (body:=Control.request f P Z C)
      (fun _ hi => Control.request_cost hf hs hi)).trans
    rw [Nat.mul_add]
    have := Control.unit_le f; unfold Control.sweep at *; omega
  refine ⟨e,j,k,?_,?_,?_,by omega⟩
  · rw [e,Frame.lefts,grid_len]; rfl
  · rw [j,Frame.rights,grid_len,Frame.n]; ring
  · simp [k,Frame.requests]

end
end MinPlus
