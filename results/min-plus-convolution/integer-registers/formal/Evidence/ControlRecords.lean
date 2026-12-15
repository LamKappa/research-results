import Evidence.ControlWord

namespace MinPlus.Control
open RealT4 RealT4.AP Scalar
noncomputable section

theorem plus_data (a b : Scalar) : (a.plus b).data = a.data+b.data := rfl
theorem times_data (a b : Scalar) : (a.times b).data = a.data*b.data := rfl
theorem load_data (a : Scalar) (v : Nat → Nat) : (a.load v).data = v a.data := rfl
theorem sub_data (a b : Scalar) : (a.sub b).data = a.data-b.data := rfl
theorem quot_data (a b : Scalar) : (a.quot b).data = a.data/b.data := rfl
theorem plus_len (a b : Scalar) : (a.plus b).len = a.len + b.len + 1 := rfl
theorem times_len (a b : Scalar) : (a.times b).len = a.len + b.len + 1 := rfl
theorem sub_len (a b : Scalar) : (a.sub b).len = a.len + b.len + 1 := rfl
theorem quot_len (a b : Scalar) : (a.quot b).len = a.len + b.len + 1 := rfl
theorem rem_len (a b : Scalar) : (a.rem b).len = a.len + b.len + 1 := rfl
theorem drop_len (a b : Scalar) : (a.dropLo b).len = a.len + b.len + 1 := rfl
theorem digit_len (a b : Scalar) : (a.digit b).len = a.len + b.len + 5 := rfl
theorem load_len (a : Scalar) (v : Nat → Nat) :
    (a.load v).len = a.len + (lit (v a.data)).len + 2 := rfl

theorem lane_big (f : Frame) : 1000 ≤ lane f := by unfold lane; omega

theorem short {f : Frame} {i : Nat} (hi : i ≤ lim f.u) : (lit i).len ≤ lane f := by
  have h := bits_mono hi
  have e : bits (lim f.u) = f.u+1 := by
    unfold bits lim
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
  change bits i + 1 ≤ _
  unfold lane; omega

theorem small {f : Frame} (hf : f.Good) {i : Nat} (hi : i < f.R) :
    (lit i).len ≤ lane f := short (Frame.single hf hi)

theorem little {f : Frame} (hf : f.Good) {i : Nat} (hi : i ≤ 4*f.n) :
    (lit i).len ≤ lane f := short (hi.trans (Frame.span hf))

theorem width_le {f : Frame} (hf : f.Good) {i : Nat} (hi : i ≤ f.w) :
    (lit i).len ≤ lane f := small hf (by
  have h : f.w < f.H := Nat.lt_two_pow_self
  unfold Frame.R; omega)

theorem depth_le {f : Frame} (hf : f.Good) {i : Nat} (hi : i ≤ f.d) :
    (lit i).len ≤ lane f := small hf (by
  have h : f.d < f.b := Nat.lt_two_pow_self
  have := Frame.roomR hf; have := f.bn; omega)

theorem Xsmall {f : Frame} (hf : f.Good) (i : Nat) : (lit (f.X i)).len ≤ lane f :=
  small hf (by have := hf.xl i; unfold Frame.R; omega)
theorem Ysmall {f : Frame} (hf : f.Good) (i : Nat) : (lit (f.Y i)).len ≤ lane f :=
  small hf (by have := hf.yl i; unfold Frame.R; omega)
theorem radix_small {f : Frame} (hf : f.Good) : (lit f.R).len ≤ lane f := by
  apply short
  rw [← f.big]
  have := Frame.roomR hf
  simpa using Nat.pow_le_pow_right (show 0 < f.R by omega) (show 1 ≤ 3 by decide)

theorem N_le (f : Frame) : f.N ≤ f.n := Nat.le_mul_of_pos_right _ f.bp
theorem b_le (f : Frame) : f.b ≤ f.n := f.bn.trans (N_le f)

/-- Each load of X or Y implements one indexed read of a prebuilt cache.
The address operands are themselves charged scalar expressions. -/
def leftCell (f : Frame) (s h l i : Nat) : Run AP.Left :=
  let a := lit l
  let j := lit i
  let b := lit f.b
  let g := a.divWord b
  let p := a.modWord b
  let z := ((g.mulWord b).addWord j).load f.X
  let row := (((a.mulWord (lit 2)).addWord ((lit s).bitAt z)).mulWord (lit f.R)).addWord (j.low (lit h))
  let x := ((lit f.H).addWord (z.low (lit s))).subWord ((a.load f.X).low (lit s))
  let key := (((j.addWord b).subWord p).mulWord (lit f.R)).addWord x
  record f (row.data,key.data,0,1) (row.len + key.len + 4)

def rightCell (f : Frame) (s q r : Nat) : Run AP.Right :=
  let a := lit q
  let j := lit r
  let z := ((a.addWord (lit f.b)).subWord j).load f.Y
  let x := ((lit f.H).addWord ((a.load f.Y).low (lit s))).subWord (z.low (lit s))
  let key := (j.mulWord (lit f.R)).addWord x
  let col := (a.mulWord (lit 2)).addWord ((lit s).bitAt z)
  record f (key.data,col.data,1) (key.len + col.len + 2)

def request (f : Frame) (P : Frame.Anchors) (Z : Frame.Choices)
    (C : Frame.Anchors) (o : Nat) : Run AP.Ask :=
  let i := lit o
  let b := lit f.b
  let k := i.divWord b
  let g := i.modWord b
  let a := (g.mulWord b).addWord (i.load (rd P))
  let q := (k.addWord (lit f.N)).subWord a
  let x := i.load (fun j => (rd Z j).1)
  let y := i.load (fun j => (rd Z j).2)
  let c := i.load (rd C)
  let row := (((a.mulWord (lit 2)).addWord x).mulWord (lit f.R)).addWord c
  let col := (q.mulWord (lit 2)).addWord y
  record f (row.data,col.data) (row.len + col.len)

theorem left_value (f : Frame) (s h l i : Nat) :
    (leftCell f s h l i).val = f.L s h l i := by
  simp only [leftCell, addWord_eq, mulWord_eq, subWord_eq, divWord_eq, modWord_eq, low_eq, bitAt_eq,
    record, plus_data, times_data, load_data, sub_data, drop_eq, digit_eq]
  rfl
theorem right_value (f : Frame) (s q r : Nat) :
    (rightCell f s q r).val = f.D s q r := by
  simp only [rightCell, addWord_eq, mulWord_eq, subWord_eq, low_eq, bitAt_eq,
    record, plus_data, times_data, load_data, sub_data, drop_eq, digit_eq]
  rfl

theorem request_value (f : Frame) (P : Frame.Anchors) (Z : Frame.Choices)
    (C : Frame.Anchors) (i : Nat) :
    (request f P Z C i).val =
      f.query (i/f.b) (i%f.b) (rd P i) (rd Z i).1 (rd Z i).2 (rd C i) := by
  simp only [request, addWord_eq, mulWord_eq, subWord_eq, divWord_eq, modWord_eq]
  rfl

variable {f : Frame} (hf : f.Good) {s h l i q r : Nat}
include hf

theorem left_cost (hs : s ≤ f.w) (hh : h ≤ f.d) (hl : l < f.N) (hi : i < f.b) :
    (leftCell f s h l i).cost ≤ unit f := by
  simp only [leftCell, addWord_eq, mulWord_eq, subWord_eq, divWord_eq, modWord_eq, low_eq, bitAt_eq]
  apply charge
  simp only [plus_len, times_len, sub_len, quot_len, rem_len, drop_len, digit_len, load_len]
  have bn := f.bn
  have hr := Frame.roomR hf
  have hn := f.np
  have eh := hf.room
  have hR := radix_small hf
  have hH := small hf (i:=f.H) (by unfold Frame.R; omega)
  have hc := small hf (i:=2) (by omega)
  have ha := small hf (i:=l) (by omega)
  have hj := small hf (i:=i) (by omega)
  have hb := small hf (i:=f.b) (by omega)
  have he := width_le hf hs
  have hd := depth_le hf hh
  have hm := Xsmall hf l
  have hz := Xsmall hf (l/f.b*f.b+i)
  have := lane_big f
  simp only [Scalar.plus, Scalar.times, quot_data, Scalar.lit] at *
  omega

theorem right_cost (hs : s ≤ f.w) (hq : q < 2*f.N) (hr : r < 2*f.b) :
    (rightCell f s q r).cost ≤ unit f := by
  simp only [rightCell, addWord_eq, mulWord_eq, subWord_eq, low_eq, bitAt_eq]
  apply charge
  simp only [plus_len,times_len,sub_len,drop_len,digit_len,load_len]
  have hn := f.np
  have hb := f.bn
  have hg := Frame.roomR hf
  have eh := hf.room
  have hR := radix_small hf
  have hH := small hf (i:=f.H) (by unfold Frame.R; omega)
  have hc := small hf (i:=2) (by omega)
  have ha := small hf (i:=q) (by omega)
  have hj := small hf (i:=r) (by omega)
  have ht := small hf (i:=f.b) (by omega)
  have he := width_le hf hs
  have hm := Ysmall hf q
  have hz := Ysmall hf (q+f.b-r)
  have := lane_big f
  simp only [Scalar.plus, sub_data, Scalar.lit] at *
  omega

theorem request_cost {P C : Frame.Anchors} {Z : Frame.Choices}
    (safe : f.Safe P Z C) (ho : i < f.n) :
    (request f P Z C i).cost ≤ unit f := by
  simp only [request, addWord_eq, mulWord_eq, subWord_eq, divWord_eq, modWord_eq]
  apply charge
  simp only [plus_len,times_len,sub_len,quot_len,rem_len,load_len]
  obtain ⟨hp,hx,hy,hc⟩ := safe i ho
  have hn := f.np
  have hb := f.bn
  have hr := Frame.roomR hf
  have hR := radix_small hf
  have hv := small hf (i:=2) (by omega)
  have hm := little hf (i:=i) (by omega)
  have hw := small hf (i:=f.b) (by omega)
  have hu := small hf (i:=f.N) (by omega)
  have ha := small hf (i:=rd P i) (by omega)
  have hX := small hf (i:=(rd Z i).1) (by omega)
  have hY := small hf (i:=(rd Z i).2) (by omega)
  have hC := small hf hc
  have := lane_big f
  simp only [Scalar.lit] at *
  omega

end
end MinPlus.Control
