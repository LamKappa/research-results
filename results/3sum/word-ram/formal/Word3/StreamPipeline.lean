import Word3.StreamTail
import Word3.StreamChainRun

/-!
A fixed composition with a separate tail alphabet. In the application
Y = p and Z = 2p-1. F = Z^e is the number of tail frequencies. The
workspace reuses the first three vectors for both kinds of transforms.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {m n : Store} {s i j a b c o R d e Y Z N t h u v : ℕ}

structure Pipeline (i j a b c o R Y Z : ℕ) where
  front : Spec Y Y Z Z
  main : Chain i j a b c o R
  back : Spec Z Z Y Z

structure Locations where
  core : Ports
  left : ℕ
  right : ℕ
  leftTemp : ℕ
  rightTemp : ℕ
  finalTemp : ℕ
  result : ℕ

def workEnd (g R d Z e : ℕ) := g+3*max (R^d) (Z^e)

structure Room (s i j a b c o R d Y Z e : ℕ) (P : Locations) : Prop where
  control : 97 ≤ P.core.work
  window : workEnd P.core.work R d Z e ≤ P.left
  left : P.left+i^d*Y^e ≤ P.right
  right : P.right+j^d*Y^e ≤ P.leftTemp
  tempA : P.leftTemp+i^d*Z^e ≤ P.rightTemp
  tempB : P.rightTemp+j^d*Z^e ≤ P.core.srcA
  srcA : P.core.srcA+Z^e*i^d ≤ P.core.srcB
  srcB : P.core.srcB+Z^e*j^d ≤ P.core.midA
  midA : P.core.midA+Z^e*a^d ≤ P.core.midB
  midB : P.core.midB+Z^e*b^d ≤ P.core.midC
  midC : P.core.midC+Z^e*c^d ≤ P.core.dst
  dst : P.core.dst+Z^e*o^d ≤ P.finalTemp
  tempC : P.finalTemp+o^d*Z^e ≤ P.result
  result : P.result+o^d*Y^e ≤ s

structure Headers (P : Locations) (i j a b c o R d Y Z e : ℕ) (m : Store) : Prop where
  main : Descriptors P.core a b c R d (Z^e) m
  left : FrontPlacement 61 Y Z e (i^d) P.core.work P.left P.leftTemp P.core.srcA m
  right : FrontPlacement 73 Y Z e (j^d) P.core.work P.right P.rightTemp P.core.srcB m
  last : BackPlacement 85 Y Z e (o^d) P.core.work P.core.dst P.finalTemp P.result m

variable {P : Locations}

theorem Headers.move (h : Headers P i j a b c o R d Y Z e m)
    (hv : ∀ k, 29 ≤ k → k < 97 → n k = m k) :
    Headers P i j a b c o R d Y Z e n :=
  ⟨h.main.move (fun _ h h' => hv _ h (by omega)),
    h.left.move (fun _ h h' => hv _ (by omega) (by omega)),
    h.right.move (fun _ h h' => hv _ (by omega) (by omega)),
    h.last.move (fun _ h h' => hv _ (by omega) (by omega))⟩

def Pipeline.code (T : Pipeline i j a b c o R Y Z) :=
  Code.seq (frontCode T.front 61) (.seq (frontCode T.front 73)
    (.seq T.main.code (backCode T.back 85)))

def Pipeline.ticks (T : Pipeline i j a b c o R Y Z) (d e : ℕ) :=
  frontTime T.front e (i^d) + frontTime T.front e (j^d) +
    T.main.ticks d (Z^e) + backTime T.back e (o^d) + 3

def Pipeline.basisExp (T : Pipeline i j a b c o R Y Z) (t h u v : ℕ) :=
  let x := T.front.mode.outExp h u u
  let y := T.front.mode.outExp h v v
  let z := T.main.midExp t x y
  T.main.last.mode.outExp t z z

def Pipeline.width (T : Pipeline i j a b c o R Y Z) (t h u v : ℕ) :=
  let x := T.front.mode.outExp h u u
  let y := T.front.mode.outExp h v v
  let z := T.basisExp t h u v
  8+t+h+bits T.code.size+T.front.width h t u u+T.front.width h t v v+
    T.main.width t h x y+T.back.width h t z z

def Pipeline.value (T : Pipeline i j a b c o R Y Z)
    (x : Index i d → Vec Y e) (y : Index j d → Vec Y e) :=
  let l := numbered (primeBank T.front x)
  let r := numbered (primeBank T.front y)
  finalBank T.back (fun t => T.main.value (l t) (r t))

def FullGuard (P : Locations) (R d o Y Z e : ℕ) (m n : Store) :=
  ∀ k ≥ 29, (k < P.core.work ∨
    (workEnd P.core.work R d Z e ≤ k ∧ k < P.leftTemp) ∨
    P.result+o^d*Y^e ≤ k) → n k = m k

theorem Room.layouts (h : Room s i j a b c o R d Y Z e P) {w : ℕ} (hsw : s ≤ w) :
    Layout s P.core.work P.left P.left P.leftTemp Y Y Z Z e (i^d) ∧
    TxSpace 69 P.leftTemp P.core.srcA (i^d) (Z^e) s w ∧
    Layout s P.core.work P.right P.right P.rightTemp Y Y Z Z e (j^d) ∧
    TxSpace 81 P.rightTemp P.core.srcB (j^d) (Z^e) s w ∧
    Allocation s i j a b c o R d (Z^e) P.core ∧
    Layout s P.core.work P.finalTemp P.finalTemp P.result Z Z Y Z e (o^d) ∧
    TxSpace 93 P.core.dst P.finalTemp (Z^e) (o^d) s w := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hu,hv,hx,hy⟩ := h
  unfold workEnd at h₁
  have he := Nat.mul_comm (Z^e) (o^d)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> first | (unfold Buffer; omega) | (unfold Above boundary; omega) |
      (unfold Far; omega)
  · constructor <;> first | (unfold Separate; omega) | omega
  · constructor <;> first | (unfold Buffer; omega) | (unfold Above boundary; omega) |
      (unfold Far; omega)
  · constructor <;> first | (unfold Separate; omega) | omega
  · constructor <;> omega
  · constructor <;> first | (unfold Buffer; omega) | (unfold Above boundary; omega) |
      (unfold Far; omega)
  · constructor <;> first | (unfold Separate; omega) | omega

theorem Pipeline.small (T : Pipeline i j a b c o R Y Z) (d : ℕ) :
    i^d ≤ R^d ∧ j^d ≤ R^d ∧ o^d ≤ R^d := by
  obtain ⟨h₁,h₂,h₃⟩ := T.main.legs d
  exact ⟨(Nat.pow_le_pow_left (radix_le T.main.first.left) _).trans h₁,
    (Nat.pow_le_pow_left (radix_le T.main.second.left) _).trans h₂,
    (Nat.pow_le_pow_left (radix_le T.main.last.result) _).trans h₃⟩

theorem Chain.slabCap (T : Chain i j a b c o R) {F : ℕ}
    {x : Fin F → Vec i d} {y : Fin F → Vec j d}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hr : R^d ≤ N^t)
    (hX : SlabCap x (N^u)) (hY : SlabCap y (N^v)) :
    SlabCap (fun l => T.value (x l) (y l)) (N^T.last.mode.outExp t
      (T.midExp t u v) (T.midExp t u v)) := by
  obtain ⟨h₁,h₂,h₃⟩ := T.legs d
  have hx := T.first.slabCap ha (h₁.trans hr) hX hX
  have hy := T.second.slabCap hb (h₂.trans hr) hY hY
  have hz := T.core.slabCap hR hr hx hy
  exact T.last.slabCap hc (h₃.trans hr) hz hz

end Word3.Stream
