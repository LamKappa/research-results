import BOne.TwoBanks

/-! Point queries after the inverse pass. The entire suffix bank
is consumed in one sweep over actual requests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X A : Type} {C : Context X} {N d : X → ℕ}

def AtSeries (C : Context X) (N d : X → ℕ)
    (f : (x : X) → Fin (N x) → Fin (d x) → A) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
      Series E (N:=d ∘ π) (fun y => f (π y) (j y))

theorem AtSeries.pull {f : (x : X) → Fin (N x) → Fin (d x) → A}
    (h : AtSeries C N d f) {Y : Type} {E : Context Y} {π : Y → X} (e : Embeds E C π) :
    AtSeries E (N ∘ π) (d ∘ π) (fun y => f (π y)) :=
  fun ⦃_ _ _⦄ g => h (e.chain g)

end BOne.Arrays
namespace BOne.Prefix
open Word3 Word3.Ram Word3.Kron Word3.IntegerTable BOne.Arrays
variable {X A U F D : Type} [Fintype U] [Fintype A] [Fintype F]
  {r : ℕ} {C : Context X} {a b d N : X → ℕ} (S : Square A U A r) (Q : D → F → ℤ)
  {t : (x : X) → Index r (a x)}
  {u v : (x : X) → (Fin (d x) → F) → (Fin (a x+b x) → A) → ℤ}
  {o : (x : X) → Fin (N x) → Fin (a x+b x) → U}
  {z : (x : X) → Fin (N x) → Fin (d x) → D}

def piece {i j n : ℕ} (p : Index r i)
    (u v : (Fin n → F) → (Fin (i+j) → A) → ℤ) (o : Fin (i+j) → U) (z : Fin n → D) :=
  let y := (Fin.appendEquiv i j).symm o
  lead S p y.1 * Stream.axisSum Q (fun η => tailSum S p (u η) (v η) y.2) z

theorem probe (n : NatFast C N) (w : Width C a) (p : Series C (N:=a) t)
    (ho : AtSeries C N (fun x => a x+b x) o) (hz : AtSeries C N d z)
    (read : BiRead C b d (back Q (slab S t u v))) :
    Paid C N N (M:=N) (fun x j => piece S Q (t x) (u x) (v x) (o x j) (z x j)) := by
  apply paid n
  intro Y E π e i hi
  let y := fun j => (Fin.appendEquiv (a (π j)) (b (π j))).symm (o (π j) (i j))
  have ro := ho e i hi
  have front : Series E (N:=a ∘ π) (fun j => (y j).1) :=
    Series.initial (m:=a ∘ π) (n:=b ∘ π) ro
  have tail : Series E (N:=b ∘ π) (fun j => (y j).2) :=
    Series.remaining (m:=a ∘ π) (n:=b ∘ π) ro (e.nat w.read)
  have first := product_map (w.pull e) (front.pair (p.pull e))
    (fun l => S.out (S.ic l.1) l.2)
  have last := read e _ _ (image S.ic tail) (hz e i hi)
  exact first.mul last

end BOne.Prefix
