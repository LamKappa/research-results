import Word3.RankSelector
import Word3.Linear
import Word3.LogCount

/-! Close clocks under addition and multiplication by an input-uniform
polynomial of bit width. Each price still denotes the complete run. -/
set_option autoImplicit false
namespace Word3.Rank.Deploy
open Word3.Ram
variable {X : Type} {n v f g : X → ℕ}

def Clock (n v f : X → ℕ) := ∃ e, ∀ x, f x ≤ charge (n x) (v x) e

namespace Clock

theorem of_le (h : Clock n v f) (hg : ∀ x, g x ≤ f x) : Clock n v g := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,fun x => (hg x).trans (h x)⟩

theorem below (n : X → ℕ) (h : ∀ x, f x ≤ v x + 1) : Clock n v f :=
  ⟨0,fun x => by simpa only [charge,pow_zero,mul_one] using h x⟩

theorem tiny (v : X → ℕ) (h : Tiny n f) : Clock n v f := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,fun x => (h x).trans (charge.ge ..)⟩

theorem const (n v : X → ℕ) (a : ℕ) : Clock n v (fun _ => a) :=
  tiny v (Tiny.const n a)

theorem add (h : Clock n v f) (hg : Clock n v g) :
    Clock n v (fun x => f x + g x) := by
  obtain ⟨e,h⟩ := h
  obtain ⟨d,hg⟩ := hg
  exact ⟨e+d+1,fun x => charge.plus (h x) (hg x)⟩

theorem extra (h : Clock n v f) (a : ℕ) :
    Clock n v (fun x => f x + a) := h.add (const n v a)

theorem mul (h : Clock n v f) (hg : Tiny n g) :
    Clock n v (fun x => f x * g x) := by
  obtain ⟨e,h⟩ := h
  obtain ⟨d,hg⟩ := hg
  refine ⟨e+d,fun x => (Nat.mul_le_mul (h x) (hg x)).trans_eq ?_⟩
  rw [charge,charge,pow_add,mul_assoc]

theorem by_left (h : Clock n v f) (hg : Tiny n g) :
    Clock n v (fun x => g x * f x) :=
  (h.mul hg).of_le fun _ => (Nat.mul_comm ..).le

theorem num (h : Clock n v f) (a : ℕ) :
    Clock n v (fun x => f x * a) := h.mul (Tiny.const n a)

theorem left (h : Clock n v f) (a : ℕ) :
    Clock n v (fun x => a * f x) := h.by_left (Tiny.const n a)

end Clock

namespace Job
variable {p k : ℕ} [hp : Fact p.Prime]

theorem raw_clock (p b κ k : ℕ) [Fact p.Prime] (n : X → ℕ) :
    Clock n n (fun x => Raw.statedTime p b κ k (n x)) := by
  have nn : Bound n n := ⟨1,fun _ => by simp⟩
  have hn := ((nn.add (Bound.const n 2)).clog (by decide : 2 ≤ 2)).tiny
  have hc := ((Tiny.const n (ApplyRam.coefficient p k κ)).mul (hn.add (Tiny.const n 1))).pow
    (Raw.runDegree p b κ k)
  exact (Clock.below n (v := n) (f := fun x => n x+1) (fun _ => le_rfl)).mul hc

theorem entries_tiny (J : X → Job p k) (n : X → ℕ)
    (dim : Tiny n (fun x => (J x).dim)) : Tiny n (fun x => (J x).H) := by
  have bound := (Tiny.const n 2).add ((Tiny.const n (p^(2*(2*k)))).mul dim)
  refine (((Tiny.const n p).mul bound).pow 2).of_le ?_
  intro x
  apply Nat.pow_le_pow_left
  exact (degree_upper p (J x).dim (2*k)).trans (Nat.mul_le_mul_left _ (max_le
    (Nat.le_add_right ..) (Nat.le_add_left ..)))

end Job
end Word3.Rank.Deploy
