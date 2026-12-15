import Evidence.ControlLoop

namespace MinPlus.Control
open Frame Scalar
noncomputable section

/-- P and C are the two materialized blocks of data needed at emission. -/
def Ready (f : Frame) (P : Anchors) (C : Table Int) :=
  ∀ i, i < f.n → rd P i < f.b ∧ 0 ≤ rd C i ∧ rd C i ≤ f.b

def scoreCell (f : Frame) (P : Anchors) (k g : Nat) : Run (Nat × Nat) :=
  let j := lit g
  let b := lit f.b
  let o := ((lit k).times b).plus j
  let i := (j.times b).plus (o.load (rd P))
  let q := ((lit k).plus (lit f.N)).sub i
  let s := (i.load f.X).plus (q.load f.Y)
  record f (i.data,s.data) (i.len+s.len)

def win (f : Frame) (P : Anchors) (k : Nat) : Nat → Run Nat
  | 0 => ⟨0,unit f⟩
  | g+1 =>
    let w := win f P k g
    let a := scoreCell f P k w.val
    let b := scoreCell f P k g
    ⟨if a.val.2 < b.val.2 then g else w.val, w.cost+a.cost+b.cost+unit f⟩

def sumCounts (f : Frame) (P : Anchors) (C : Table Int) (k s : Nat) : Nat → Run Int
  | 0 => ⟨0,unit f⟩
  | g+1 =>
    let w := sumCounts f P C k s g
    let a := scoreCell f P k g
    let o := ((lit k).times (lit f.b)).plus (lit g)
    let x := signedRead C o.data
    let r := record f (w.val + if a.val.2 = s then x.val else 0)
      (x.cost+o.len+(lit w.val.natAbs).len+(lit s).len+10)
    ⟨r.val, w.cost+a.cost+r.cost+unit f⟩

def emit (f : Frame) (T k : Nat) (P : Anchors) (C : Table Int) : Run Signed.Out :=
  let w := win f P k f.b
  let r := scoreCell f P k w.val
  let n := sumCounts f P C k r.val.2 f.b
  let out := record f (Signed.Out.mk (8*(T:Int)-r.val.2) r.val.1 (k-r.val.1) n.val.toNat)
    ((lit T).len + (lit r.val.2).len + (lit r.val.1).len + (lit k).len + (lit n.val.natAbs).len + 20)
  ⟨out.val, w.cost+r.cost+n.cost+out.cost⟩

def scores (f : Frame) (P : Anchors) (k g : Nat) := (scoreCell f P k g).val.2
def counts (f : Frame) (C : Table Int) (k g : Nat) := rd C (k*f.b+g)

theorem win_val (f : Frame) (P : Anchors) (k g : Nat) :
    (win f P k g).val = Diag.winner g (scores f P k) := by
  induction g with
  | zero => rfl
  | succ g ih => rw [win, Diag.winner]; dsimp only; rw [ih]; rfl

theorem sum_val (f : Frame) (P : Anchors) (C : Table Int) (k s g : Nat) :
    (sumCounts f P C k s g).val = Diag.gather g (scores f P k) (counts f C k) s := by
  induction g with
  | zero => rfl
  | succ g ih =>
    simp only [sumCounts,Diag.gather,record,ih]
    rfl

theorem emit_val (f : Frame) (T k : Nat) (P : Anchors) (C : Table Int) :
    (emit f T k P C).val = Wire.emit f T k P C := by
  simp only [emit,win_val,sum_val,record]
  rfl

variable {f : Frame} {P : Anchors} {C : Table Int} {k g : Nat}
  (hf : f.Good) (hr : Ready f P C) (hk : k < f.N)

include hk in
theorem output_index (hg : g < f.b) : k*f.b+g < f.n := by
  have h := Nat.mul_le_mul_right f.b hk
  rw [Nat.succ_mul] at h
  unfold n; omega

include hr hk in
theorem score_index (hg : g < f.b) : (scoreCell f P k g).val.1 < f.N :=
  f.al hg (hr _ (output_index hk hg)).1

include hf in
theorem score_value (P : Anchors) (k g : Nat) : scores f P k g < f.R := by
  let i := g*f.b + rd P (k*f.b+g)
  change f.X i + f.Y (k+f.N-i) < 4*f.H
  have := hf.xl i
  have := hf.yl (k+f.N-i)
  omega

include hr hk in
theorem sum_bound (hg : g ≤ f.b) (s : Nat) :
    (sumCounts f P C k s g).val.natAbs ≤ f.N := by
  rw [sum_val]
  have h := Diag.gather_bounds (b:=g) (w:=f.b) (scores f P k) (counts f C k) s
    (fun i hi => (hr _ (output_index hk (hi.trans_le hg))).2)
  have e : g*f.b ≤ f.N := Nat.mul_le_mul_right _ hg
  omega

include hf hr hk

theorem score_cost (hg : g < f.b) : (scoreCell f P k g).cost ≤ unit f := by
  unfold scoreCell; apply charge
  have hR := Frame.roomR hf
  have hn := f.np
  have hb := f.bn
  have hp := (hr _ (output_index hk hg)).1
  have hb' := small hf (i:=f.b) (by omega)
  have hn' := small hf (i:=f.N) (by omega)
  have ha := small hf (i:=rd P (k*f.b+g)) (by omega)
  have hi := small hf (i:=k) (by omega)
  have hj := small hf (i:=g) (by omega)
  have hx := Xsmall hf (g*f.b + rd P (k*f.b+g))
  have hy := Ysmall hf (k+f.N-(g*f.b+rd P (k*f.b+g)))
  have := lane_big f
  simp only [plus_len,times_len,sub_len,load_len]
  simp only [Scalar.plus,Scalar.times,sub_data,Scalar.load,Scalar.lit] at *
  omega

theorem win_cost (hg : g ≤ f.b) : (win f P k g).cost ≤ (1+3*g)*unit f := by
  induction g with
  | zero => simp [win]
  | succ g ih =>
    have prev := ih (by omega)
    have hw : (win f P k g).val < f.b := by
      rw [win_val]
      by_cases h : g = 0
      · rw [h, Diag.winner]; exact f.bp
      · exact (Diag.winner_ok _ (by omega : 0 < g)).1.trans_le (by omega)
    have ha := score_cost hf hr hk hw
    have hb := score_cost hf hr hk (show g < f.b from hg)
    rw [win]
    dsimp only
    rw [show 1+3*(g+1)=1+3*g+3 by omega,Nat.add_mul]
    omega

theorem sum_cost {s : Nat} (hs : s < f.R) (hg : g ≤ f.b) :
    (sumCounts f P C k s g).cost ≤ (1+3*g)*unit f := by
  induction g with
  | zero => simp [sumCounts]
  | succ g ih =>
    have prev := ih (by omega)
    have hgo : g < f.b := hg
    have hn := output_index hk hgo
    have hread := signed_cost hf hn (hr _ hn).2
    have ha := score_cost hf hr hk hgo
    have hR := Frame.roomR hf
    have hν := f.np
    have hb := f.bn
    have hv := sum_bound hr hk (show g ≤ f.b by omega) s
    have hS := small hf hs
    have hG := small hf (i:=g) (by omega)
    have hK := small hf (i:=k) (by omega)
    have hB := small hf (i:=f.b) (by omega)
    have hV := small hf (i:=(sumCounts f P C k s g).val.natAbs) (by omega)
    have := lane_big f
    have hm : (signedRead C (k*f.b+g)).cost +
        (((lit k).times (lit f.b)).plus (lit g)).len +
        (lit (sumCounts f P C k s g).val.natAbs).len + (lit s).len + 10 ≤ 999*lane f := by
      rw [plus_len,times_len]; omega
    rw [sumCounts]
    dsimp only
    rw [show 1+3*(g+1)=1+3*g+3 by omega,Nat.add_mul]
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add prev ha)
      (charge f _ hm)) _).trans ?_
    omega

theorem emit_cost {T : Nat} (ht : T < f.R) :
    (emit f T k P C).cost ≤ 10*f.b*unit f := by
  let w := win f P k f.b
  let r := scoreCell f P k w.val
  let a := sumCounts f P C k r.val.2 f.b
  have hV : w.val < f.b := by
    unfold w; rw [win_val]; exact (Diag.winner_ok _ f.bp).1
  have hI : r.val.1 < f.N := score_index hr hk hV
  have hS : r.val.2 < f.R := score_value hf _ _ _
  have hA : a.val.natAbs ≤ f.N := sum_bound hr hk (Nat.le_refl _) _
  have ht' := small hf ht
  have hs := small hf hS
  have hR := Frame.roomR hf
  have hk' := small hf (i:=k) (by omega)
  have hi := small hf (i:=r.val.1) (by omega)
  have hn := small hf (i:=a.val.natAbs) (by omega)
  have := lane_big f
  have hm : (lit T).len + (lit r.val.2).len + (lit r.val.1).len + (lit k).len +
      (lit a.val.natAbs).len + 20 ≤ 999*lane f := by omega
  unfold emit
  dsimp only
  have ha := win_cost hf hr hk (Nat.le_refl f.b)
  have hb := score_cost hf hr hk hV
  have hc := sum_cost hf hr hk hS (Nat.le_refl f.b)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc)
    (charge f _ hm)).trans ?_
  nlinarith only [Nat.mul_le_mul_right (unit f) (show 1 ≤ f.b from f.bp)]

end
end MinPlus.Control
