import Evidence.ControlMerge
import Evidence.ControlInput

namespace MinPlus.Control
open Frame Scalar
noncomputable section

def putBits : Nat → Nat → Run (List Bool)
  | 0, _ => ⟨[],1⟩
  | w+1, z =>
    let x := lit z
    let b := x.rem (lit 2)
    let q := x.quot (lit 2)
    let r := putBits w q.data
    ⟨decide (b.data = 1) :: r.val, r.cost + (b.len+q.len+(lit w).len+10)^3⟩

def putRow (w : Nat) (o : Signed.Out) : Run Wire.Row :=
  let a := putBits w o.value.natAbs
  let b := putBits w o.left
  let c := putBits w o.right
  let d := putBits w o.ties
  ⟨((decide (o.value < 0),a.val), b.val,c.val,d.val),
    a.cost+b.cost+c.cost+d.cost+((lit o.value.natAbs).len+10)^3⟩

def finishRow (f : Frame) (T : Nat) (P : Anchors) (C : Table Int) (k : Nat) :=
  let o := emit f T k P C
  let r := putRow f.w o.val
  Run.mk r.val (o.cost+r.cost)

def flush (f : Frame) (T m : Nat) (P : Anchors) (C : Table Int) :=
  walk (unit f) m (finishRow f T P C)

theorem putBits_val (w z : Nat) : (putBits w z).val = Wire.write w z := by
  induction w generalizing z with
  | zero => rfl
  | succ w ih =>
    rw [putBits,Wire.write]
    dsimp only
    rw [ih]
    rfl

theorem putRow_val (w : Nat) (o : Signed.Out) : (putRow w o).val = Wire.put w o := by
  simp only [putRow,putBits_val,Wire.put]

theorem flush_val (f : Frame) (T m : Nat) (P : Anchors) (C : Table Int) :
    (flush f T m P C).val =
      ((List.range m).map (fun k => Wire.emit f T k P C)).map (Wire.put f.w) := by
  simp only [flush,walk_val,finishRow,putRow_val,emit_val,List.map_map,Function.comp_def]

variable {f : Frame} {w g k z T m : Nat} {P : Anchors} {C : Table Int}
  (hf : f.Good) (hr : Ready f P C) (hk : k < f.N) (hT : T < f.R)

include hf
theorem putBits_cost (hw : w ≤ f.w) (hz : z ≤ RealT4.AP.lim f.u) :
    (putBits w z).cost ≤ (w+1)*unit f := by
  induction w generalizing z with
  | zero =>
    rw [putBits,zero_add,one_mul,unit_eq]
    exact base_fee _
  | succ w ih =>
    have hr := ih (by omega) ((Nat.div_le_self z 2).trans hz)
    have ht := short (f:=f) hz
    have hl := width_le hf (show w ≤ f.w by omega)
    have hm : (((lit z).rem (lit 2)).len + ((lit z).quot (lit 2)).len +
        (lit w).len+10)^3 ≤ unit f := by
      apply Nat.pow_le_pow_left
      have h₂ : (lit 2).len = 3 := rfl
      rw [rem_len,quot_len]
      have := lane_big f
      omega
    rw [putBits,Nat.succ_mul]
    exact Nat.add_le_add hr hm

include hr hk hT in
theorem row_cost :
    (putRow f.w (emit f T k P C).val).cost ≤ (4*(f.w+1)+1)*unit f := by
  let v := win f P k f.b
  let i := scoreCell f P k v.val
  let j := sumCounts f P C k i.val.2 f.b
  let o := (emit f T k P C).val
  have hw : v.val < f.b := by
    unfold v
    rw [win_val]
    exact (Diag.winner_ok _ f.bp).1
  have hg : i.val.2 < f.R := score_value hf P k _
  have hi : i.val.1 < f.N := score_index hr hk hw
  have hc : j.val.natAbs ≤ f.N := sum_bound hr hk (Nat.le_refl _) _
  have hrad := Frame.roomR hf
  have hpad := f.np
  have hh : 8*f.R ≤ RealT4.AP.lim f.u := by
    rw [← f.big,pow_succ,pow_two]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have ha : o.value.natAbs ≤ RealT4.AP.lim f.u := by
    change (8*(T:Int)-(i.val.2:Int)).natAbs ≤ _
    omega
  have hb : o.left ≤ RealT4.AP.lim f.u := by change i.val.1 ≤ _; omega
  have hd : o.right ≤ RealT4.AP.lim f.u := by change k-i.val.1 ≤ _; omega
  have he : o.ties ≤ RealT4.AP.lim f.u := by change j.val.toNat ≤ _; omega
  have hx : ((lit o.value.natAbs).len+10)^3 ≤ unit f := by
    have := short (f:=f) ha
    have := lane_big f
    exact Nat.pow_le_pow_left (by omega : _ ≤ 1000*lane f) 3
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (putBits_cost hf (Nat.le_refl _) ha) (putBits_cost hf (Nat.le_refl _) hb))
    (putBits_cost hf (Nat.le_refl _) hd)) (putBits_cost hf (Nat.le_refl _) he)) hx).trans ?_
  exact le_of_eq (by ring)

include hr hT in
theorem flush_cost (hm : m ≤ f.N) :
    (flush f T m P C).cost ≤ (4*f.w+20)*sweep f := by
  have h : ∀ k, k < m → (finishRow f T P C k).cost ≤
      10*f.b*unit f + (4*(f.w+1)+1)*unit f := by
    intro k hk
    exact Nat.add_le_add (emit_cost hf hr (hk.trans_le hm) hT) (row_cost hf hr (hk.trans_le hm) hT)
  refine (walk_cost (u:=unit f) h).trans ?_
  have h1 := Nat.mul_le_mul_right (unit f) (hm.trans (N_le f))
  have h2 := Nat.mul_le_mul_right (unit f) (Nat.mul_le_mul_right f.b hm)
  have h3 := Nat.mul_le_mul_right f.w h1
  have h4 := unit_le f
  unfold sweep at *
  unfold n at *
  nlinarith only [h1,h2,h3,h4]

end
end MinPlus.Control
