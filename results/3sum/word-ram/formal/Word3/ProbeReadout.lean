import Word3.ProbeSigned

/-!
Consume the dense merged buffers from the serial kernel. A finite list of
signed bilinear inputs suffices to populate the exact three tables required
by Selected.cell_run. The dense computation itself is a separate component.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

open Carry
variable [Fact p.Prime] {d : ℕ}

abbrev Table (p m a : ℕ) := Buffer ℤ p (directRows p m a)
  (Fin a) (HeaderSpace p (25*m)) (SourceEnd p (25*m))

abbrev Emit (p m a : ℕ) := (ℤ → ℤ) → (ℤ → ℤ) → Table p m a

def corrected (b : Fixed p (25*m)) (a : ℕ)
    (L : Physical p m a ℤ (tailRows p m a)) (seed : Emit p m a) : Emit p m a :=
  fun fa fb => adjust b (candidate b a) L (rightAt p m a) (leftAt p m a (tailRows p m a)) fa fb
    (Nat.le_of_lt_succ (selected p m a (tailRows p m a)).isLt) (seed fa fb)

variable (b : Fixed p (25*m)) (a : ℕ) (x : Instance) (radix offset : ℕ)
    (q : Pattern d) (B : Serial p b) (seed : Emit p m a)

def Initial (fa fb : ℤ → ℤ) : Prop :=
  Seeded b (candidate b a) (retained b a x radix offset q) fa fb B
    (Nat.le_of_lt_succ (selected p m a (tailRows p m a)).isLt) (seed fa fb)

theorem read_one (hb : Certified p b) (hp : 4 < p) (fa fb : ℤ → ℤ)
    (h : Initial b a x radix offset q B seed fa fb)
    (j : Fin x.c) (e : Rank.Dig p (highRows p m a)) :
    corrected b a (retained b a x radix offset q) seed fa fb (x.C j,highMap p m a e) =
    Word3.Zero.bilinear
      (Selected.part x p radix offset rankOrder (highRows p m a) (lowRows p m a)
        (tailRows p m a) (reports b a x radix offset) q j e) fa fb := by
  have hu := all_cells b (candidate b a) (retained b a x radix offset q)
    (rightAt p m a) (leftAt p m a (tailRows p m a)) fa fb B _ hb hp _ h
    (x.C j) (Grouped.key_mem x.C j) (highMap p m a e).1 (highMap p m a e).2
  exact hu.trans (retained_read b a x radix offset q j e fa fb)

def monomial (t : ℤ → Fin 6 → ℤ) (d radix offset : ℕ)
    (f : ℤ → ℤ) (j : ℕ) (u : Word3.Zero.Term (d+1) j) (i : ℤ) :=
  f i * Word3.Zero.factor t (Word3.Cell.src d radix offset i) u

def channels (run : Emit p m a) (d radix offset : ℕ) (j : Fin x.c)
    (e : Rank.Dig p (highRows p m a)) (N : ℕ) (f g : ℤ → ℤ) :=
  Word3.Zero.rowsSpec (d:=d+1) N (fun i u =>
    run (monomial Word3.Zero.xTerm d radix offset f i u)
      (monomial Word3.Zero.yTerm d radix offset g i u) (x.C j,highMap p m a e))

def tables (j : Fin x.c) (e : Rank.Dig p (highRows p m a)) : Word3.Cell.Tables :=
  let run := corrected b a (retained b a x radix offset q) seed
  let N := 2*p^rankOrder
  ⟨channels a x run d radix offset j e (2*N) (fun _ => 1) (fun _ => 1),
    channels a x run d radix offset j e N (Word3.Cell.channel x.A) (Word3.Cell.channel x.B),
    channels a x run d radix offset j e N (Grouped.mass x.A x.f) (Grouped.mass x.B x.g)⟩

theorem readouts (hb : Certified p b) (hp : 4 < p)
    (h : ∀ fa fb, Initial b a x radix offset q B seed fa fb)
    (j : Fin x.c) (e : Rank.Dig p (highRows p m a)) :
    tables b a x radix offset q seed j e =
      Selected.readouts x p radix offset rankOrder (highRows p m a) (lowRows p m a)
        (tailRows p m a) (reports b a x radix offset) q j e := by
  let run := corrected b a (retained b a x radix offset q) seed
  let live := Selected.part x p radix offset rankOrder (highRows p m a) (lowRows p m a)
    (tailRows p m a) (reports b a x radix offset) q j e
  have hu (N : ℕ) (f g : ℤ → ℤ) :
      channels a x run d radix offset j e N f g = Word3.Cell.readSpec radix offset N d live f g := by
    unfold channels Word3.Cell.readSpec
    apply congrArg (Word3.Zero.rowsSpec (d:=d+1) N)
    funext i u
    exact read_one b a x radix offset q B seed hb hp _ _ (h _ _) j e
  unfold tables
  dsimp only
  rw [hu,hu,hu]
  rfl

end Word3.Probe.Axes
