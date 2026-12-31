import BOne.IntervalRank
import BOne.ScatterGuard

/-! Physical binary descent from a local rank. The state is a
short integer combining a block number and a residual rank.
Only existing numbers below the population are requested. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace BOne.Interval
open Word3 Word3.Ram Word3.Ram.Counter
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {N d : X → ℕ} {P : (x : X) → Fin (N x) → Prop} [∀ x, DecidablePred (P x)]

structure Counts (C : Context X) (N d : X → ℕ) (P : (x : X) → Fin (N x) → Prop)
    [∀ x, DecidablePred (P x)] : Prop where
  count : NatFast C N
  width : Width C d
  bound : ∀ x, N x ≤ 2^d x
  read : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ {k b : Y → ℕ}, NatFast E k → NatFast E b →
      (∀ y, k y ≤ d (π y)) → (∀ y, b y < N (π y) ∨ b y = 0) →
        NatFast E (fun y => mass (P (π y)) (k y) (b y))

theorem Counts.pull (h : Counts C N d P) (e : Embeds E C π) :
    Counts E (N ∘ π) (d ∘ π) (fun y => P (π y)) :=
  ⟨e.nat h.count,h.width.pull e,fun _ => h.bound _,fun i => h.read (e.chain i)⟩

theorem Counts.number (h : Counts C N d P) :
    NatFast C (fun x => (population (P x)).card) :=
  (h.read C.self h.width.read (.const C 0) (fun _ => le_rfl) (fun _ => .inr rfl)).change
    fun x => root _ (h.bound x)

theorem left_bound {n : ℕ} {p : Fin n → Prop} [DecidablePred p]
    (i : Fin n) (a : p i) (k : ℕ) : 2 * (state p i (k+1)/(n+1)) < n := by
  rw [(pair p i a _).1,step]
  have l : node k i ≤ i.val := Nat.div_le_self .. 
  omega

theorem next_read {z l : X → ℕ} (n : NatFast C N) (u : NatFast C z) (v : NatFast C l) :
    NatFast C (fun x => next (N x) (z x) (l x)) := by
  have r := n.add (.const C 1)
  have a := u.mod r fun _ => Nat.succ_pos _
  have b := (NatFast.const C 2).mul (u.div r)
  exact NatFast.ite (P:=fun x => z x%(N x+1) < l x) (a.lt v)
    ((b.mul r).add a) (((b.add (.const _ 1)).mul r).add (a.sub v))

theorem Counts.select (h : Counts C N d P)
    (j : (x : X) → Fin (population (P x)).card) (r : NatFast C (fun x => (j x).val)) :
    NatFast C (fun x => (member (P x) (h.bound x) (j x)).val) := by
  let i := fun x => member (P x) (h.bound x) (j x)
  have a (x : X) : P x (i x) := accepts _ _ _
  let u := fun x k => state (P x) (i x) k
  let v := fun x k => (u x k:ℤ)
  have w := h.count.word
  obtain ⟨k,hk⟩ := (w.mul (w.add (Bound.const _ 1))).add w
  have sm : Held C.n d v := Counter.Held.of_nat k
    (fun x _ _ => (state_le (P x) (i x) (a x) _).trans (hk x))
  have result : NatFast C (fun x => u x 0) := by
    refine NatFast.fold (U:=u) h.width.read h.width.short.tiny sm ?_ ?_
    · exact r.change fun x => (first _ (h.bound x) (j x)).symm
    intro f hf
    let A := env C d v f hf
    have e := down C d v f hf
    have pos := index h.width.read.word v f hf
    have count := e.nat h.count
    have z : NatFast A (fun y => u y.1 (y.2.val+1)) := acc sm f hf
    have b := (NatFast.const A 2).mul (z.div (count.add (.const _ 1)))
    have m := h.read e pos b (fun y => y.2.isLt.le)
      (fun y => .inl (left_bound (i y.1) (a y.1) y.2.val))
    exact (next_read count z m).change fun y => descend _ (i y.1) (a y.1) y.2.val
  exact (result.div (h.count.add (.const _ 1))).change fun x => bottom _ (i x)

end BOne.Interval
