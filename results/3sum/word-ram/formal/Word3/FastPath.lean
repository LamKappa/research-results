import Word3.Fill
import Word3.SourceGroup

/-! A read-only sparse tree lookup consumes one low-order bit per step.
A missing path follows the null node, whose data word is zero. -/
set_option autoImplicit false
namespace Word3.Trie
open Ram Ram.Counter

theorem descend_more (d p x : ℕ) :
    descend (d+1) p x = 2*descend d p x + x / 2^d % 2 := by
  induction d generalizing p x with
  | zero => simp [descend]
  | succ d h =>
    rw [descend,h,descend,Nat.div_div_eq_div_mul,pow_succ' 2 d]

theorem key_more (d x : ℕ) :
    key (d+1) x = 2*key d x + x / 2^d % 2 := descend_more d _ _

variable {X : Type} {C : Context X} {B d f cap : X → ℕ} {t : X → Directory}

structure Access (C : Context X) (B cap : X → ℕ) (t : X → Directory) : Prop where
  base : NatFast C B
  size : Bound C.n cap
  top : ∀ x, (t x).top ≤ cap x
  room : ∀ {x D m}, C.ready x D m → past (B x) (cap x) ≤ D.words
  valid : ∀ {x D m}, C.ready x D m → Holds (B x) (t x) m

def node (t : X → Directory) (d f : X → ℕ) (x : X) (i : ℕ) :=
  (t x).ptr (key (d x-i) (f x))

theorem Access.down (h : Access C B cap t) (hd : Width C d) (hf : NatFast C f)
    (a : ℕ) (ha : C.first ≤ a) :
    let V := fun x i => (node t d f x i:ℤ)
    NatFast (env C d V a ha) (fun y => node t d f y.1 y.2.val) := by
  intro V
  let A := env C d V a ha
  have em := Counter.down C d V a ha
  have ac : NatFast A (fun y => node t d f y.1 (y.2.val+1)) := by
    obtain ⟨k,hk⟩ := h.size
    exact acc (V:=V) (Counter.Held.of_nat k (fun x _ _ =>
      ((t x).bound _).trans ((h.top x).trans (hk x)))) a ha
  have j := index hd.read.word V a ha
  have z := (em.nat hd.read).sub (j.add (NatFast.const _ 1))
  have small := (em.length hd.short).of_le
    (fun y => Nat.sub_le (d y.1) (y.2.val+1))
  have bit := (em.nat hf).fixedDigit z small 2 (by decide)
  have adr := ((em.nat h.base).add ((NatFast.const A 3).mul ac)).add bit
  apply adr.load
  · rintro ⟨x,i⟩ D m h₀
    let y := d x-(i.val+1)
    have b : f x / 2^y % 2 < 2 := Nat.mod_lt _ (by decide)
    have hb := h.room (em.ready h₀)
    have ht := ((t x).bound (key y (f x))).trans (h.top x)
    have he := (h.valid (em.ready h₀)).jump _ (desc_pos (by decide : 0 < 1) y (f x)) _ b
    change B x + 3*(t x).ptr (key y (f x))+f x / 2^y % 2 < D.words ∧
      m (edge (B x) ((t x).ptr (key y (f x))) (f x / 2^y % 2)) =
      ((t x).ptr (key (d x-i.val) (f x)):ℤ)
    refine ⟨?_,?_⟩
    · change past (B x) (cap x) ≤ D.words at hb
      unfold past edge at hb;omega
    · rw [show d x-i.val=y+1 by unfold y;omega,key_more]
      exact he
  · exact (em.bound h.size).of_le (fun y => ((t y.1).bound _).trans (h.top y.1))

theorem Access.path (h : Access C B cap t) (hd : Width C d) (hf : NatFast C f) :
    NatFast C (fun x => (t x).ptr (key (d x) (f x))) := by
  obtain ⟨k,hk⟩ := h.size
  apply NatFast.fold (U:=node t d f) hd.read hd.short.tiny
    (Counter.Held.of_nat k fun x _ _ => ((t x).bound _).trans ((h.top x).trans (hk x)))
  · apply (NatFast.const C 1).change
    intro x
    simp [node,key,descend,Directory.root]
  · exact h.down hd hf

end Word3.Trie
