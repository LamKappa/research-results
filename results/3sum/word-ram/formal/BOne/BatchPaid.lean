import BOne.BatchProbe

/-! Frequency transform, transposed inverse and the final output
sweep. The two intermediate banks coexist only within this batch. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
namespace BOne.Prefix
open Word3 Word3.Ram Word3.Kron Word3.IntegerTable BOne.Arrays
variable {X A U F D : Type} [Fintype A] [Nonempty A] [Fintype U]
  [Fintype F] [Nonempty F] [Fintype D] [Nonempty D]
  {r : ℕ} {C : Context X} {a b d N : X → ℕ} (S : Square A U A r) (Q : D → F → ℤ)
  {t : (x : X) → Index r (a x)}
  {u v : (x : X) → (Fin (d x) → F) → (Fin (a x+b x) → A) → ℤ}
  {o : (x : X) → Fin (N x) → Fin (a x+b x) → U}
  {z : (x : X) → Fin (N x) → Fin (d x) → D}

def volume (F : Type) [Fintype F] (r : ℕ) (b d : X → ℕ) (x : X) :=
  r^b x * Fintype.card F ^ d x

def batchSpace (F : Type) [Fintype F] (r : ℕ) (b d N : X → ℕ) (x : X) :=
  N x + 13*volume F r b d x

def batchCost (F : Type) [Fintype F] (r : ℕ) (b d N : X → ℕ) (x : X) :=
  N x + 2*volume F r b d x

theorem piece_run (hr : 0 < r) (q : Fintype.card D ≤ Fintype.card F)
    (n : NatFast C N) (w : Width C a) (l : Width C b) (p : Width C d)
    (h : BiRead C d (fun x => a x+b x) u) (g : BiRead C d (fun x => a x+b x) v)
    (ho : AtSeries C N (fun x => a x+b x) o) (hz : AtSeries C N d z)
    (cap : ∀ x, Fintype.card A ^ (a x+b x) ≤ r^b x)
    (j : Series C (N:=a) t) :
    Paid C (batchSpace F r b d N) (batchCost F r b d N)
      (M:=N) (fun x i => piece S Q (t x) (u x) (v x) (o x i) (z x i)) := by
  let fst := span (Fintype.card F) d (Mix.axis r b)
  let snd := span r b (entries F d)
  let outer := panel 8 (Fintype.card F) d (Mix.axis r b)
  let inner := panel 3 r b (entries F d)
  let ans := fun x i => piece S Q (t x) (u x) (v x) (o x i) (z x i)
  have hw : NatFast C (fun x => N x+inner x) :=
    n.add ((NatFast.const C 4).mul ((l.capacity r).mul (p.capacity (Fintype.card F))))
  have body : Paid C (fun x => N x+inner x+outer x) (fun x => fst x+(snd x+N x))
      (M:=N) ans := by
    have a₁ := slab_bank S hr w l p j h g cap
    refine a₁.use Fintype.card_pos hr p l (W:=fun x => N x+inner x)
      (L:=fun x => snd x+N x) (g:=ans) hw ?_
    intro Y E π e table
    have a₂ := back_bank Q hr q (l.pull e) (p.pull e) table
    refine a₂.use hr Fintype.card_pos (l.pull e) (p.pull e) (W:=N ∘ π)
      (L:=N ∘ π) (g:=fun y => ans (π y)) (e.nat n) ?_
    intro Z H ρ i values
    have a' := e.chain i
    exact probe S Q (a'.nat n) (w.pull a') (j.pull a') (ho.pull a') (hz.pull a') values
  refine body.enlarge ?_ ?_
  · intro x
    apply le_of_eq
    dsimp only [outer,inner,panel,span,Mix.axis,entries,batchSpace,volume]
    ring
  · intro x
    apply le_of_eq
    dsimp only [fst,snd,span,Mix.axis,entries,batchCost,volume]
    ring

end BOne.Prefix
