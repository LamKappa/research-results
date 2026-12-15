import Evidence.ControlRecords

namespace MinPlus.Control
open RealT4 Frame Scalar
noncomputable section

def batch (e : Engine) (f : Frame) (s h : Nat) (P : Anchors)
    (Z : Choices) (C : Anchors) : Run (Table Int) :=
  let x := rectangle (unit f) f.N f.b (leftCell f s h)
  let y := rectangle (unit f) (2*f.N) (2*f.b) (rightCell f s)
  let q := walk (unit f) f.n (request f P Z C)
  let r := e f.u x.val y.val q.val
  ⟨r.val.toArray, x.cost+y.cost+q.cost+r.cost+(r.val.length+1)*unit f⟩

def price (p : Nat → Nat → Nat) (f : Frame) := p f.n f.u + 40 * sweep f

variable {f : Frame} {e : Engine} {p : Nat → Nat → Nat}
  {P C : Anchors} {Z : Choices} {s h i t : Nat}
  (hE : Contract e p) (hf : f.Good)
include hf

/-- The signed word copied from any of our products fits in a block count. -/
theorem bounded_reply (safe : f.Safe P Z C) (s h : Nat) (hi : i < f.n) :
    0 ≤ rd (f.batch s h P Z C).val i ∧ rd (f.batch s h P Z C).val i ≤ f.b := by
  obtain ⟨hp,hx,hy,hc⟩ := safe i hi
  obtain ⟨hk,hg⟩ := f.idx hi
  rw [read_batch hf safe s h hi, raw hf hk hg hp hx hy hc]
  unfold total
  generalize f.b = b
  -- The sum has exactly b binary summands.
  exact (by
    have hh := Diag.indicator_stats (List.range b) (fun z =>
      Diag.score (f.U (i % b)) (f.V (i / b) (i % b)) s z =
        Diag.score (f.U (i % b)) (f.V (i / b) (i % b)) s (rd P i) ∧
      dig s (f.U (i % b) z) = (rd Z i).1 ∧
      dig s (f.V (i / b) (i % b) z) = (rd Z i).2 ∧ z / 2^h = rd C i)
    exact ⟨hh.1, by simpa only [List.length_range] using hh.2.1⟩)

include hE

theorem batch_run (safe : f.Safe P Z C) (hs : s ≤ f.w) (hh : h ≤ f.d) :
    (batch e f s h P Z C).val = (f.batch s h P Z C).val ∧
    (batch e f s h P Z C).cost ≤ price p f := by
  let x := rectangle (unit f) f.N f.b (leftCell f s h)
  let y := rectangle (unit f) (2*f.N) (2*f.b) (rightCell f s)
  let q := walk (unit f) f.n (request f P Z C)
  let r := e f.u x.val y.val q.val
  have hx : x.val = f.lefts s h := by
    simp only [x, rect_val, left_value, Frame.lefts]
  have hy : y.val = f.rights s := by
    simp only [y, rect_val, right_value, Frame.rights]
  have hq : q.val = f.requests P Z C := by
    simp only [q, walk_val, request_value, Frame.requests]
  have hr : r.val = IntegerAP.solve f.u (f.lefts s h) (f.rights s) (f.requests P Z C) ∧
      r.cost ≤ p f.n f.u := by
    unfold r
    rw [hx,hy,hq]; exact hE hf safe s h
  have ho : r.val.length = f.n := by
    rw [hr.1,IntegerAP.solve_eq (legal hf safe s h)]
    simp [requests]
  have a : x.cost ≤ 6*sweep f := by
    rw [sweep, ← Nat.mul_assoc]
    exact rect_cost (fun _ hl _ hi => left_cost hf hs hh hl hi) f.np f.bp
  have b : y.cost ≤ 24*sweep f := by
    rw [show 24*sweep f = 6*(2*f.N*(2*f.b))*unit f by unfold sweep n; ring]
    exact rect_cost (fun _ hq _ hr => right_cost hf hs hq hr) (by have := f.np; omega) (by have := f.bp; omega)
  have c : q.cost ≤ 3*sweep f := by
    apply (walk_cost (u:=unit f) (n:=f.n) (body:=request f P Z C) (fun _ hi => request_cost hf safe hi)).trans
    rw [Nat.mul_add]
    have := unit_le f; unfold sweep at *; omega
  refine ⟨congrArg List.toArray hr.1,?_⟩
  change x.cost+y.cost+q.cost+r.cost+(r.val.length+1)*unit f ≤ _
  rw [ho,Nat.succ_mul]
  have he : f.n*unit f = sweep f := rfl
  have := unit_le f
  unfold price; omega

/-- A counted pass for the two-bit constants, and the initial segment table. -/
def zeros (f : Frame) := tab f (fun _ => record f (0:Nat) 1)
def flags (f : Frame) (x y : Nat) := tab f (fun _ =>
  record f (x,y) ((lit x).len + (lit y).len))

theorem ask_run (hp : f.optimal (t+1) P) (ht : t+1 ≤ f.w)
    {x y : Nat} (hx : x < 2) (hy : y < 2) :
    let z := flags f x y
    let c := zeros f
    let a := batch e f (t+1) f.d P z.val c.val
    a.val = (f.ask t P x y).val ∧ z.cost+c.cost+a.cost ≤ 6*sweep f+price p f := by
  intro z c a
  have ez : z.val = f.fill x y := tab_val _ _
  have ec : c.val = f.zeroes := tab_val _ _
  have h1 : z.cost ≤ 3*sweep f := by
    apply tab_cost; intro _ _
    apply charge
    have he := Frame.roomR hf
    have hn := f.np
    have hX := small hf (i:=x) (by omega)
    have hY := small hf (i:=y) (by omega)
    omega
  have h2 : c.cost ≤ 3*sweep f := by
    apply tab_cost; intro _ _
    exact charge _ _ (by have := lane_big f; omega)
  unfold a
  rw [ez,ec]
  obtain ⟨hv,hc⟩ := batch_run hE hf (allsafe hf hp hx hy) ht (Nat.le_refl f.d)
  exact ⟨hv,Nat.add_le_add (by omega) hc⟩

end
end MinPlus.Control
