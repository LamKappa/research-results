import DD.Tile.Check
set_option exponentiation.threshold 512
/-!
Collect rows directly as one unsigned integer. The low 240 bits carry
the sum of the multipliers. Clearing the bias recovers the exact residual
in the two-channel evaluator. This avoids retaining all intermediate
digraphs of projections during kernel reduction.
-/
namespace DD.Tile.Fast
open Packed Finset
def tagBase : ℕ := 2^240
def bias : ℕ := 2^141
def money : ℕ → ℕ
  | 0 => 0
  | n+1 => bias + base * money n
def envelope := money ncell
def link (p : Packed) := 1 + tagBase * (envelope + p.n - p.p)
def tag (p : Packed) := if p.cap ≤ bias then link p else 0

def sum (s : Sheet) (m : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,w =>
    if w == 0 then 0 else
      let i := w % 2048
      (if m.testBit i then (w / 2048 % widthC) * tag (s.row i) else 0) +
        sum s m n (w / (2048*widthC))

def cmp (p n : ℕ) : Bool :=
  (pad ncell+p-n) &&& pad ncell == pad ncell &&
    (pad ncell+n-p) &&& pad free == pad free
def pass (s : Sheet) (m fac code : ℕ) :=
  let u := sum s m 48 code
  0 < fac && fac < widthC && s.head.cap ≤ bias &&
    cmp (fac*s.head.p+u/tagBase) (fac*s.head.n+u%tagBase*envelope)

def valid (s : Sheet) (m : ℕ) : Chart → Bool
  | .done n code => pass s m n code
  | .split j a b c d =>
    (s.count j ≤ 4) && valid s (m ||| s.mark j 0) a &&
      valid s (m ||| s.mark j 1) b &&
      ((s.count j ≤ 2) || valid s (m ||| s.mark j 2) c) &&
      ((s.count j ≤ 3) || valid s (m ||| s.mark j 3) d)

theorem money_word (n) : money n = word n (fun _ => bias) := by
  induction n with
  | zero => simp [money,word]
  | succ n ih => rw [word_succ,money,ih]

variable {x : ℕ → ℝ} {s : Sheet} {m n : ℕ}

theorem below {v : Packed} {a : ℝ} (h : v.Holds x a) (c : v.cap ≤ bias) :
    v.p ≤ envelope := by
  obtain ⟨p,q,u,_,le,_⟩ := h
  rw [u,envelope,money_word,word,word]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_right _
    ((Nat.le_add_right ..).trans ((le i (mem_range.mp hi)).trans c))

structure Rolled (x : ℕ → ℝ) (n r : ℕ) : Prop where
  out : ∃ (t : ℕ) (v : Packed), t ≤ n*widthC ∧ Credit x v ∧
    v.cap ≤ t*bias ∧ r + tagBase*v.p = t + tagBase*(t*envelope+v.n)

namespace Rolled
variable {r k l : ℕ}
theorem nil (x : ℕ → ℝ) (n : ℕ) : Rolled x n 0 := by
  refine ⟨⟨0,Packed.zero,Nat.zero_le _,Credit.zero x,?_⟩⟩
  simp [Packed.zero]
theorem one {v : Packed} (h : Credit x v) {w : ℕ} (hw : w ≤ widthC) :
    Rolled x 1 (w * tag v) := by
  rw [tag]
  split
  · rename_i hv
    obtain ⟨a,ha,nn⟩ := h
    have p := (below ha hv).trans (Nat.le_add_right envelope v.n)
    refine ⟨⟨w,v.scale w,by simpa using hw,⟨_,ha.scale w,mul_nonneg (Nat.cast_nonneg _) nn⟩,
      Nat.mul_le_mul_left w hv,?_⟩⟩
    let m := envelope+v.n-v.p
    have z : m+v.p = envelope+v.n := Nat.sub_add_cancel p
    change w*(1+tagBase*m)+tagBase*(w*v.p) = w+tagBase*(w*envelope+w*v.n)
    rw [←mul_add w envelope v.n,←z];ring
  · rw [mul_zero];exact nil _ _
theorem join (h : Rolled x n r) (g : Rolled x k l) :
    Rolled x (n+k) (r+l) := by
  obtain ⟨t,v,a,b,c,d⟩ := h.out
  obtain ⟨u,w,i,j,p,q⟩ := g.out
  refine ⟨⟨t+u,v.join w,by rw [add_mul];exact add_le_add a i,b.join j,?_,?_⟩⟩
  · rw [add_mul];exact add_le_add c p
  · dsimp only [Packed.join]
    rw [mul_add,add_add_add_comm,d,q];ring
theorem collect (h : Enabled s x m) (n code : ℕ) : Rolled x n (sum s m n code) := by
  induction n generalizing code with
  | zero => exact nil _ _
  | succ n ih =>
    rw [sum]
    split
    · exact nil _ _
    · rw [Nat.add_comm n 1]
      apply Rolled.join _ (ih _)
      split
      · rename_i hmask
        exact one (h _ hmask) (Nat.mod_lt _ (by decide)).le
      · exact nil _ _
end Rolled

theorem cmp_eq {a b c d : ℕ} (h : a+d = c+b) : cmp a b = cmp c d := by
  have h1 : pad ncell + a - b = pad ncell + c - d := by omega
  have h2 : pad ncell + b - a = pad ncell + d - c := by omega
  rw [cmp,cmp,h1,h2]

theorem decoded {f r : ℕ} {a : ℝ} (fit : s.Fits x a) (h : Enabled s x m)
    (ok : pass s m f r) : 0 ≤ a := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hf,ub⟩,hc⟩,test⟩ := ok
  let u := sum s m 48 r
  obtain ⟨t,v,ts,⟨b,ht,hb⟩,cap,encoded⟩ := (Rolled.collect h 48 r).out
  change u + tagBase*v.p = t + tagBase*(t*envelope+v.n) at encoded
  have tiny : t < tagBase := ts.trans_lt (by decide)
  have mod : u%tagBase = t := by
    have c := congrArg (· % tagBase) encoded
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt tiny] using c
  have div : u/tagBase + v.p = t*envelope + v.n := by
    have c := congrArg (· / tagBase) encoded
    simpa only [Nat.add_mul_div_left _ _ (by decide : 0 < tagBase),Nat.div_eq_of_lt tiny,zero_add] using c
  have sumBound : f*s.head.cap+v.cap < high := by
    exact (add_le_add (Nat.mul_le_mul ub.le hc) (cap.trans (Nat.mul_le_mul_right bias ts))).trans_lt
      (by decide)
  have aux : cmp (f*s.head.p+u/tagBase) (f*s.head.n+u%tagBase*envelope) =
      cmp (f*s.head.p+v.n) (f*s.head.n+v.p) := by
    rw [mod];apply cmp_eq;omega
  change cmp (f*s.head.p+u/tagBase) (f*s.head.n+u%tagBase*envelope) = true at test
  rw [aux] at test
  have pr : ((s.head.scale f).join v.flip).check := by
    change (decide (f*s.head.cap+v.cap < high) && _ && _) = true
    rw [decide_eq_true sumBound,Bool.true_and]
    exact test
  have lower := ((fit.target.scale f).join ht.flip).sound fit.hx pr
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (f:ℝ)*a) (by exact_mod_cast hf)

theorem sound {a : ℝ} (fit : s.Fits x a) (h : Enabled s x m) {p : Chart}
    (ok : valid s m p) : 0 ≤ a := by
  induction p generalizing m with
  | done f z => exact decoded fit h (f:=f) (r:=z) ok
  | split j a b c d ia ib ic id =>
    simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨size,va⟩,vb⟩,vc⟩,vd⟩ := ok
    obtain ⟨i,hi,enabled⟩ := fit.cover j
    have h' := h.combine enabled
    have co : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases co with rfl|rfl|rfl|rfl
    · exact ia h' va
    · exact ib h' vb
    · exact ic h' (vc.resolve_left (by omega))
    · exact id h' (vd.resolve_left (by omega))

end DD.Tile.Fast
