import BOne.GridSource

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.GridLemma
open Word3 Word3.Ram BOne.Seven

variable {κ p m J b w s : ℕ} [Fact p.Prime] {T : Size.Parameters κ p m J b}
open Emitter
namespace Grid
variable {A : Size.Plan T}

theorem size_read (A : Size.Plan T) (w : ℕ) : Width (context A w) reps := by
  constructor
  · apply NatFast.port (NatFast.const _ 0)
    · intro x D u hx
      rw [hx.1,hx.2.1,tape]
      exact ⟨Nat.succ_pos _,rfl⟩
    exact ⟨1,fun x => by rw [pow_one];exact x.enough.trans (Nat.le_add_right x.N 2)⟩
  refine ⟨1,fun x => ?_⟩
  have h : x.reps ≤ (x.N+2).log2 :=
    (Nat.le_log2 (Nat.succ_ne_zero _)).mpr (x.lower.trans (Nat.le_add_right x.N 2))
  rw [one_mul,Ram.bits]
  exact h.trans (Nat.le_add_right _ _)

theorem N_read (A : Size.Plan T) (w : ℕ) : NatFast (context A w) N := by
  apply ((size_read A w).capacity (p^(unit*m))).change
  intro x
  rw [N,Size.largest,←pow_mul]

variable {Y : Type} {B : Context Y} {π : Y → Grid A w}
  (e : Embeds B (context A w) π)
  {z : (y : Y) → PairSite p m (π y).reps}
  (h : NatFast B (fun y => (siteIndex (z y)).val))
include e h

theorem read_row (j : ℕ) (hj : j < 8) :
    Ram.Fast B (fun y => row (π y).data (z y) j) := by
  have hi : NatFast B (fun y => address (z y) j) :=
    (((NatFast.const _ 8).mul h).add (NatFast.const _ j)).add (NatFast.const _ 1)
  apply Ram.Fast.port hi
  · intro y D u hu
    have hz := e.ready hu
    rw [hz.1,hz.2.1]
    exact GridLemma.read (π y).data (z y) hj
  refine ⟨w+1,fun y => ?_⟩
  rw [e.n]
  exact row_bound _ (π y).weights _ _

theorem read_color {α : Type} [Fintype α] [Nonempty α]
    (v : (y : Y) → Fin (π y).reps → α) (j : ℕ) (hj : j < 8)
    (he : ∀ y, row (π y).data (z y) j=(number (v y) : ℤ)) : Series B v := by
  have hr : NatFast B (fun y => number (v y)) := (read_row e h j hj).change he
  exact Series.unpack Fintype.card_pos (Fintype.equivFin α) ((size_read A w).pull e) hr

omit e h in
theorem readable (A : Size.Plan T) (w : ℕ) :
    Readable (context A w) p m reps (fun x => x.data) := by
  refine ⟨size_read A w,?_⟩
  intro Y B π e z hz hy
  have hi : NatFast B (fun y => (siteIndex (z y)).val) :=
    (hz.pair hy).pack_auto ((size_read A w).pull e) (Fintype.equivFin (Symbol p m))
  exact ⟨read_color e hi _ 0 (by decide) (fun _ => rfl),
    read_color e hi _ 1 (by decide) (fun _ => rfl),read_color e hi _ 2 (by decide) (fun _ => rfl),
    read_color e hi _ 3 (by decide) (fun _ => rfl),read_color e hi _ 4 (by decide) (fun _ => rfl),
    read_color e hi _ 5 (by decide) (fun _ => rfl),read_row e hi 6 (by decide),
    read_row e hi 7 (by decide)⟩

end Grid

end BOne.GridLemma
