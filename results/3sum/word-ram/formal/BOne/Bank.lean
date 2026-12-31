import BOne.GridRun

/-! A bank indexed by two independent series. Both orientations
use charged base conversion and ordinary RAM loads. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace BOne.Arrays
open Word3 Word3.Ram Word3.Ram.Counter
variable {X A B : Type} {r s k : ℕ} {C : Context X} {a b V : X → ℕ}
  {ea : A ≃ Fin r} {eb : B ≃ Fin s}
  {v : (x : X) → (Fin (a x) → A) → (Fin (b x) → B) → ℤ}

def rowGrid (ea : A ≃ Fin r) (eb : B ≃ Fin s) {a b : X → ℕ}
    (v : (x : X) → (Fin (a x) → A) → (Fin (b x) → B) → ℤ)
    (x : X) (i : Fin (r^a x)) (j : Fin (s^b x)) :=
  v x ((Numbering.vectors ea _).symm i) ((Numbering.vectors eb _).symm j)

def BiRead (C : Context X) (a b : X → ℕ)
    (v : (x : X) → (Fin (a x) → A) → (Fin (b x) → B) → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ (i : (y : Y) → Fin (a (π y)) → A) (j : (y : Y) → Fin (b (π y)) → B),
      Series E (N:=a ∘ π) i → Series E (N:=b ∘ π) j → Ram.Fast E (fun y => v (π y) (i y) (j y))

theorem BiRead.pull (h : BiRead C a b v) {Y : Type} {E : Context Y} {π : Y → X}
    (p : Embeds E C π) : BiRead E (a ∘ π) (b ∘ π) (fun y => v (π y)) :=
  fun ⦃_ _ _⦄ i => h (p.chain i)

theorem BiRead.flip (h : BiRead C a b v) :
    BiRead C b a (fun x j i => v x i j) :=
  fun ⦃_ _ _⦄ e i j hi hj => h e j i hj hi

theorem BiRead.fix (h : BiRead C a b v)
    {j : (x : X) → Fin (a x) → A} (t : Series C j) :
    Access C b (fun x => v x (j x)) :=
  fun ⦃_ _ _⦄ e i hi => h e _ i (t.pull e) hi

def span (r : ℕ) (a V : X → ℕ) (x : X) := r^a x*V x
def panel (k r : ℕ) (a V : X → ℕ) (x : X) := (k+1)*span r a V x

structure Bank (C : Context X) (ea : A ≃ Fin r) (eb : B ≃ Fin s)
    (a b V : X → ℕ) (k : ℕ)
    (v : (x : X) → (Fin (a x) → A) → (Fin (b x) → B) → ℤ) : Prop where
  fits : ∀ x, s^b x ≤ V x
  small : Modest C (rowGrid ea eb v)
  code : Can C (panel k r a V) (span r a V) (flatten (rowGrid ea eb v))

theorem Bank.consume (h : Bank C ea eb a b V k v) (hr : 0 < r) (hs : 0 < s)
    (w : Width C a) (l : Width C b) {N W L : X → ℕ}
    {g : (x : X) → Fin (N x) → ℤ} (hw : NatFast C W)
    (next : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      BiRead E (a ∘ π) (b ∘ π) (fun y => v (π y)) →
      Can E (W ∘ π) (L ∘ π) (N:=N ∘ π) (fun y => g (π y))) :
    Can C (fun x => W x+panel k r a V x) (fun x => span r a V x+L x) g := by
  have bound (x : X) : r^a x * s^b x ≤ panel k r a V x :=
    (Nat.mul_le_mul_left _ (h.fits x)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine join (W:=W) (L:=L) (U:=N) h.code h.small.flat bound hw ?_
  intro Y E π e u
  refine next e ?_
  intro Z H ρ z i j hi hj
  have m := e.chain z
  have t := u z (fun y => finProdFinEquiv (Numbering.vectors ea _ (i y),Numbering.vectors eb _ (j y)))
    ((hj.pack (l.pull m) hs eb).add ((m.nat (l.capacity s)).mul (hi.pack (w.pull m) hr ea)))
  exact t.change fun _ => by simp only [flatten,rowGrid,Equiv.symm_apply_apply]

end BOne.Arrays
