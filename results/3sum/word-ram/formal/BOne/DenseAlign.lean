import BOne.AlignCost
import BOne.Subtraction

/-! The exact matrix chosen in the plan is sufficient for the
dense numerator and its normalization. The same paid vector gives
every folded output of the signed box identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Size.Plan
open Word3 Word3.Ram BOne.Seven BOne.Arrays
variable {κ p m J b : ℕ} [hp : Fact p.Prime] {T : Parameters κ p m J b} (A : Plan T)

open Emitter
attribute [local irreducible] BOne.Size.Plan.copies

theorem divided (n : ℕ) (D : Seven.Data p m (A.depth n))
    (P : Certificate.Dye p m (A.depth n)) (i : Fin (A.queries n)) :
    Layer.quotient T.design.book.encoding T.design.g A.dense.L A.dense.M T.design.cut_le
      (s:=A.lead n) (h:=A.back n) D P (point D P i) (target D P i) =
      Emitter.dense T.design D P i :=
  Layer.sum_exact (a:=A.lead n) (c:=A.back n) T.design.book.encoding T.design.g
    A.dense.L A.dense.M T.design.cut_le D P A.dense.exactM (point D P i) (target D P i)

variable {X : Type} {B : Context X} {n s : X → ℕ}

abbrev atDepth (a c : ℕ → ℕ) (n : ℕ) := A.dense.depth (a n) (c n)
abbrev atNumber (a c : ℕ → ℕ) (n : ℕ) := Emitter.card p m (A.atDepth a c n)
abbrev atSpace (a c : ℕ → ℕ) (n : ℕ) :=
  A.atNumber a c n + Layer.denseSpace (Fr p m) A.baseRank c (A.atDepth a c) (A.atNumber a c) n
abbrev atTime (a c : ℕ → ℕ) (n : ℕ) :=
  Layer.denseTime (Fr p m) J A.baseRank a c (A.atDepth a c) (A.atNumber a c) n + A.atNumber a c n

theorem general (a c : ℕ → ℕ) (w : Width B (a ∘ n)) (l : Width B (c ∘ n))
    (cap : ∀ x, Fintype.card (Fin A.dense.power → Layer.X (H p m) (E p m) (U p m) J) ^
      (a x+c x) ≤ A.baseRank ^ c x)
    {D : (x : X) → Seven.Data p m (A.atDepth a c (n x))}
    {P : (x : X) → Certificate.Dye p m (A.atDepth a c (n x))}
    (h : Readable B p m (A.atDepth a c ∘ n) D) (e : Marked B p m (A.atDepth a c ∘ n) P) :
    Paid B (A.atSpace a c ∘ n) (A.atTime a c ∘ n) (M:=A.atNumber a c ∘ n)
      (fun x => Emitter.dense T.design (D x) (P x)) := by
  have : Nonempty (Fr p m) := ⟨fun _ => ⟨0,Nat.succ_pos _⟩⟩
  have t := Emitter.ready A.dense.L h e
  have cmd := Layer.normalized (a:=a ∘ n) (c:=c ∘ n) (N:=A.atNumber a c ∘ n)
    (D:=D) (P:=P) (z:=fun x => point (D x) (P x)) (t:=fun x => target (D x) (P x))
    T.design.book.encoding T.design.g A.dense.L A.dense.M T.design.cut_le
    A.base_pos (frequencies p m) w l (fun x => cap (n x)) t
  refine cmd.replace ?_
  intro x i
  exact Layer.sum_exact (a:=a (n x)) (c:=c (n x)) T.design.book.encoding T.design.g
    A.dense.L A.dense.M T.design.cut_le (D x) (P x) A.dense.exactM
      (point (D x) (P x) i) (target (D x) (P x) i)

theorem bridge (a c d : ℕ → ℕ)
    (eq : ∀ j, d j = A.dense.depth (a j) (c j))
    (caps : ∀ j, Fintype.card (Fin A.dense.power → Layer.X (H p m) (E p m) (U p m) J) ^
      (a j+c j) ≤ A.baseRank ^ c j)
    (width : Width B (d ∘ n) → Width B (a ∘ n) ∧ Width B (c ∘ n))
    (clocks : ∀ j, 100 ≤ level p m (d j) →
      let N := fun i => card p m (d i)
      N j + Layer.denseSpace (Fr p m) A.baseRank c d N j ≤ level p m (d j) ^ (memBits+2) ∧
      Layer.denseTime (Fr p m) J A.baseRank a c d N j + N j ≤ level p m (d j) ^ (timeBits+3))
    {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}
    (h : Readable B p m s D) (e : Marked B p m s P)
    (align : ∀ x, s x = d (n x)) (big : ∀ x, 100 ≤ level p m (s x)) :
    Paid B (fun x => level p m (s x)^(memBits+2)) (fun x => level p m (s x)^(timeBits+3))
      (M:=fun x => card p m (s x)) (fun x => Emitter.dense T.design (D x) (P x)) := by
  have ed : d = A.atDepth a c := funext eq
  subst d
  have es : s = A.atDepth a c ∘ n := funext align
  subst s
  obtain ⟨w,l⟩ := width h.length
  exact (A.general (n:=n) a c w l caps h e).enlarge
    (fun x => (clocks (n x) (big x)).1)
    (fun x => (clocks (n x) (big x)).2)

theorem dense_run {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}
    (h : Readable B p m s D) (e : Marked B p m s P)
    (align : ∀ x, s x = A.depth (n x)) (big : ∀ x, 100 ≤ level p m (s x)) :
    Paid B (fun x => level p m (s x)^(memBits+2)) (fun x => level p m (s x)^(timeBits+3))
      (M:=fun x => card p m (s x)) (fun x => Emitter.dense T.design (D x) (P x)) := by
  refine A.bridge (n:=n) A.lead A.back A.depth (fun _ => rfl) A.short_fits
    (A.lengths (n:=n)) ?_ h e align big
  have v := A.paid_bounds
  unfold denseWords denseTicks depthLevel queries at v
  exact v

end BOne.Size.Plan
