import Word3.MergeIndex
import Word3.LinkSource

/-! The same dense job serves a tentative rank screen, a retained
projection or a final signed monomial. Enumeration is by distinct key. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

abbrev depth (m k n : ℕ) := Scale.outer m k n
abbrev copies (m k n : ℕ) := k * depth m k n

structure Task (T : Routes.Kit κ p m k) (w : ℕ) where
  n : ℕ
  large : Scale.cutoff κ m k ≤ n
  v : ℕ
  rounds : v = depth m k n
  e : ℕ
  tail : e ≤ tailRows p m (k*v)
  data : Physical p m (k*v) ℤ e
  a : ℕ → ℤ
  b : ℕ → ℤ
  c : ℕ → ℤ
  orderA : Link.Indexes data.left a
  orderB : Link.Indexes data.right b
  orderC : Link.Indexes data.target c
  lengthA : data.left.card ≤ n
  lengthB : data.right.card ≤ n
  rows : ℕ
  lengthC : rows ≤ n
  position : ℤ → ℕ
  boundC : ∀ z ∈ data.target, position z < rows
  inject : ∀ u ∈ data.target, ∀ v ∈ data.target, position u = position v → u=v
  fa : ℤ → ℤ
  fb : ℤ → ℤ
  leftSize : ∀ z ∈ data.left, (fa z).natAbs ≤ (n+2)^w
  rightSize : ∀ z ∈ data.right, (fb z).natAbs ≤ (n+2)^w

namespace Task
variable (x : Task T w)
abbrev l := k*x.v
abbrev d := directRows p m x.l
abbrev h := highRows p m x.l
abbrev j := (selected p m x.l x.e).val
abbrev W := bitsPer p m x.l
abbrev R := candidate T.block x.l
abbrev z := Scale.root m k x.v
theorem level : x.j ≤ x.W := Nat.le_of_lt_succ (selected p m x.l x.e).isLt
theorem fit : Scale.Fits (Scale.unit m k) x.n x.z := by
  unfold z;rw [x.rounds];exact Scale.large_fit T.cfg x.large
theorem grid : Grid p m x.l x.z := by
  unfold l z;rw [x.rounds];exact grid_of_settings T.cfg x.large
theorem target_size : x.data.target.card ≤ x.n := by
  have e : (x.data.target.image x.position).card = x.data.target.card :=
    Finset.card_image_of_injOn (fun _ h _ g => x.inject _ h _ g)
  rw [←e]
  apply le_trans _ x.lengthC
  rw [←Finset.card_range x.rows]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨y,h,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (x.boundC y h)

def panel : Link.Panel ℤ T.block :=
  ⟨x.d,x.l,x.e,x.data,x.R,x.a,x.b,x.c,x.orderA,x.orderB,x.orderC⟩

abbrev A := Direct p x.d
abbrev U := Axes.Full p (25*m) x.l
abbrev I := Fin x.l → Fin T.block.batches
abbrev S := Binary (x.W-x.j)
abbrev Chunk := (x.A × (Origin x.d × x.I)) × x.S

def batches := Budget.groups p m x.l T.block.batches x.e
def count := x.data.left.card+x.data.right.card
def cells := x.rows*p^x.h
def result := Seed.initial T x.data x.fa x.fb x.level
def location (c : ℤ) (g : x.A) (f : x.U) :=
  x.position c * p^x.h + (Numbering.labels p x.h ((highMap p m x.l).symm (g,f))).val

def owner (c : ℤ) (g : x.A) (f : x.U) : x.Chunk :=
  let v := x.data.z c
  let q := v.1.1 + v.1.1 - g
  ((g,origin q,Routes.ids T.route (frame v.1.2 v.2.1 f)),back x.level (nameOf q))

end Task
end Word3.DenseJob
