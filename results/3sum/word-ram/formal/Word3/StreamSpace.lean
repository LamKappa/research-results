import Word3.StreamPipeline

/-!
Peak storage. A single window of three maximum-length vectors suffices.
The persistent part contains no product of the tail count and the rank
volume. The two input slabs, two transposes and one output transpose are
included. No buffer is assumed free because its entries are zero.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {i j a b c o R d e Y Z N t h u v K : ℕ}

def packedPorts (i j a b c o R d Y Z e : ℕ) : Locations :=
  let x := workEnd 97 R d Z e
  let y := x+i^d*Y^e
  let u := y+j^d*Y^e
  let v := u+i^d*Z^e
  let p := v+j^d*Z^e
  let q := p+Z^e*i^d
  let a' := q+Z^e*j^d
  let b' := a'+Z^e*a^d
  let c' := b'+Z^e*b^d
  let z := c'+Z^e*c^d
  let w := z+Z^e*o^d
  let out := w+o^d*Z^e
  ⟨⟨97,p,q,a',b',c',z⟩,x,y,u,v,w,out⟩

def pipelineSpace (i j a b c o R d Y Z e : ℕ) :=
  97+3*max (R^d) (Z^e) + Y^e*(i^d+j^d+o^d) +
    Z^e*(2*i^d+2*j^d+a^d+b^d+c^d+2*o^d)

theorem packedPorts_ok (i j a b c o R d Y Z e : ℕ) :
    Room (pipelineSpace i j a b c o R d Y Z e) i j a b c o R d Y Z e
      (packedPorts i j a b c o R d Y Z e) := by
  constructor <;> simp only [packedPorts,pipelineSpace,workEnd] <;> first | exact le_rfl | ring_nf; exact le_rfl

theorem Pipeline.space_bound (T : Pipeline i j a b c o R Y Z)
    (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) (d e : ℕ) :
    pipelineSpace i j a b c o R d Y Z e ≤
      97+3*max (R^d) (Z^e)+12*Z^e*K^d := by
  have h₁ := Nat.pow_le_pow_left ha d
  have h₂ := Nat.pow_le_pow_left hb d
  have h₃ := Nat.pow_le_pow_left hc d
  have h₄ := Nat.pow_le_pow_left ((radix_le T.main.first.left).trans ha) d
  have h₅ := Nat.pow_le_pow_left ((radix_le T.main.second.left).trans hb) d
  have h₆ := Nat.pow_le_pow_left ((radix_le T.main.last.result).trans hc) d
  have h₇ := Nat.pow_le_pow_left (radix_le T.front.left) e
  have hleft := Nat.mul_le_mul h₇ (show i^d+j^d+o^d ≤ 3*K^d by omega)
  have hright := Nat.mul_le_mul_left (Z^e)
    (show 2*i^d+2*j^d+a^d+b^d+c^d+2*o^d ≤ 9*K^d by omega)
  rw [pipelineSpace,show 12*Z^e*K^d = Z^e*(3*K^d)+Z^e*(9*K^d) by ring]
  omega

theorem Pipeline.space_main (T : Pipeline i j a b c o R Y Z) (hK : 1 ≤ K)
    (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) (d e : ℕ) :
    pipelineSpace i j a b c o R d Y Z e ≤ 97+3*R^d+15*Z^e*K^d := by
  have h₀ : Z^e ≤ Z^e*K^d := by simpa using Nat.mul_le_mul_left (Z^e) (Nat.one_le_pow d K hK)
  apply (T.space_bound ha hb hc d e).trans
  rw [Nat.mul_assoc 12,Nat.mul_assoc 15]
  omega

theorem Pipeline.space_fit (T : Pipeline i j a b c o R Y Z)
    (hN : 2 ≤ N) (hR : 1 < R) (hr : R^d ≤ N^t) (hz : Z^e ≤ N^h) :
    pipelineSpace i j a b c o R d Y Z e ≤ N^T.width t h u v := by
  have hstep := T.space_main (by omega : 1 ≤ R) (radix_le T.main.core.left)
    (radix_le T.main.core.right) (radix_le T.main.core.result) d e
  have h₁ : 1 ≤ N^(t+h) := Nat.one_le_pow _ _ (by omega)
  have h₂ : R^d ≤ N^(t+h) := hr.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h₃ : Z^e*R^d ≤ N^(t+h) := by
    rw [Nat.pow_add,Nat.mul_comm]; exact Nat.mul_le_mul hr hz
  apply hstep.trans
  apply le_trans _ (Nat.pow_le_pow_right (by omega)
    (show 8+(t+h) ≤ T.width t h u v by simp only [Pipeline.width]; omega))
  rw [Nat.pow_add N 8,Nat.mul_assoc 15]
  have hmax := Nat.mul_le_mul_right (N^(t+h)) (Nat.pow_le_pow_left hN 8)
  omega

def tailFactor (Z : ℕ) := 196 + windowFactor Z + 336

theorem tail_bound {T : Spec Y Y Z Z} (hZ : 1 < Z) {count : ℕ} (hc : 1 ≤ count) :
    frontTime T e count ≤ count * (tailFactor Z * ((e+1)*Z^e)) := by
  have hp : 1 ≤ Z^e := Nat.one_le_pow _ _ (by omega)
  have h₀ : e+1 ≤ count*((e+1)*Z^e) := by
    have he : e+1 ≤ (e+1)*Z^e := by simpa using Nat.mul_le_mul_left (e+1) hp
    exact he.trans (by simpa using Nat.mul_le_mul_right ((e+1)*Z^e) hc)
  have h₁ := Nat.mul_le_mul_left count
    (show Z^e ≤ (e+1)*Z^e by rw [Nat.succ_mul]; omega)
  have htime := T.ticks_bound hZ e count
  rw [frontTime, show count*(tailFactor Z*((e+1)*Z^e)) =
    count*(windowFactor Z*((e+1)*Z^e)) + (196+336)*(count*((e+1)*Z^e)) by
      unfold tailFactor; ring]
  omega

theorem tail_back_bound {T : Spec Z Z Y Z} (hZ : 1 < Z) {count : ℕ} (hc : 1 ≤ count) :
    backTime T e count ≤ count * (tailFactor Z * ((e+1)*Z^e)) := by
  have hp : 1 ≤ Z^e := Nat.one_le_pow _ _ (by omega)
  have h₀ : e+1 ≤ count*((e+1)*Z^e) := by
    have he : e+1 ≤ (e+1)*Z^e := by simpa using Nat.mul_le_mul_left (e+1) hp
    exact he.trans (by simpa using Nat.mul_le_mul_right ((e+1)*Z^e) hc)
  have h₁ := Nat.mul_le_mul_left count
    (show Z^e ≤ (e+1)*Z^e by rw [Nat.succ_mul]; omega)
  have htime := T.ticks_bound hZ e count
  rw [backTime,Nat.mul_comm (Z^e) count, show count*(tailFactor Z*((e+1)*Z^e)) =
    count*(windowFactor Z*((e+1)*Z^e)) + (196+336)*(count*((e+1)*Z^e)) by
      unfold tailFactor; ring]
  omega

theorem Pipeline.ticks_bound (T : Pipeline i j a b c o R Y Z)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hZ : 1 < Z)
    (hi : 0 < i) (hj : 0 < j) (ho : 0 < o) (d e : ℕ) :
    T.ticks d e ≤
      4*(196+90*d)+558+Z^e*(chainFactor a b c R*((d+1)*R^d)) +
        3*R^d*(tailFactor Z*((e+1)*Z^e)) := by
  obtain ⟨h₁,h₂,h₃⟩ := T.small d
  have hl := (tail_bound (T := T.front) (e := e) hZ (Nat.one_le_pow d i hi)).trans
    (Nat.mul_le_mul_right _ h₁)
  have hr := (tail_bound (T := T.front) (e := e) hZ (Nat.one_le_pow d j hj)).trans
    (Nat.mul_le_mul_right _ h₂)
  have hz := (tail_back_bound (T := T.back) (e := e) hZ (Nat.one_le_pow d o ho)).trans
    (Nat.mul_le_mul_right _ h₃)
  have hm := T.main.ticks_bound ha hb hc hR d (Z^e)
  rw [Pipeline.ticks,Nat.mul_assoc 3 (R^d)]
  omega

end Word3.Stream
