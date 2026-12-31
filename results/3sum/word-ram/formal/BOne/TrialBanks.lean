import BOne.ClipRead

/-! Store the two full evaluation tables. Each high label is
processed by the same paid compact rectangular transform. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size BOne.Arrays
variable {p m : ℕ} [hp : Fact p.Prime] {X Y : Type} {B : Context X} {G : Context Y}
    {π : Y → X} {s : X → ℕ} {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}
open BOne.Screen BOne.Flag
variable {J b : ℕ} (T : Certificate p m J b)
    {t : X → ℕ}

abbrev Freq (p m : ℕ) := Fintype.card (AxisF p m)
abbrev Highs (p m : ℕ) [Fact p.Prime] := Fintype.card (H p m)
def scoreWidth (p m : ℕ) (s : X → ℕ) (x : X) := Freq p m ^ s x

theorem width_pos (p m : ℕ) : 0 < Freq p m :=
  Fintype.card_pos_iff.mpr ⟨(fun _ => ⟨0,Nat.succ_pos _⟩,fun _ => ⟨0,Nat.succ_pos _⟩)⟩

theorem low_fits (p m : ℕ) [Fact p.Prime] : Fintype.card (Low p m) ≤ Freq p m := by
  simp only [Low,E,U,Binary.Dg,Freq,AxisF,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,ZMod.card]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Transform.width_lt p).1 _)
    (Nat.pow_le_pow_left (Transform.width_lt p).1 _)

abbrev SourceBank (B : Context X) (p m : ℕ) [Fact p.Prime] (s : X → ℕ) :=
  Bank B (Fintype.equivFin (H p m)) (Fintype.equivFin (AxisF p m))
    s s (scoreWidth p m s) 3

variable (L : Integral (kernelForScore p m))

theorem transform {u : (x : X) → (Fin (s x) → H p m) → (Fin (s x) → Low p m) → ℤ}
    (w : Width B s) (f : BiRead B s s u) :
    SourceBank B p m s (fun x i => Word3.Stream.axisSum L.fromData (u x i)) := by
  refine Arrays.build _ Fintype.card_pos (width_pos p m) w w (fun _ => le_rfl) ?_
  intro Y E π e i hi
  exact rect_upper L.fromData (Fintype.equivFin (AxisF p m)) (width_pos p m)
    (w.pull e) ((f.pull e).fix hi) (low_fits p m) le_rfl

theorem for_trial (h : Readable B p m s D) (k : FrontMap B p m s P) (w : NatFast B t) :
    SourceBank B p m s (fun x => Score.intLeft L (D x) (P x) (frontClip p m (s x) (t x))) ∧
    SourceBank B p m s (fun x => Score.intRight L (D x) (P x) (frontClip p m (s x) (t x))) := by
  obtain ⟨f,g⟩ := source_read h k w
  have r := transform L h.length f
  have u := transform L h.length g
  simp_rw [show ∀ x i, Word3.Stream.axisSum L.fromData
      (Score.fromLeft (D x) (P x) (frontClip p m (s x) (t x)) i) =
      Score.intLeft L (D x) (P x) (frontClip p m (s x) (t x)) i
      from fun x i => funext (Score.on_left L (D x) (P x) (frontClip p m _ (t x)) i)] at r
  simp_rw [show ∀ x i, Word3.Stream.axisSum L.fromData
      (Score.fromRight (D x) (P x) (frontClip p m (s x) (t x)) i) =
      Score.intRight L (D x) (P x) (frontClip p m (s x) (t x)) i
      from fun x i => funext (Score.on_right L (D x) (P x) (frontClip p m _ (t x)) i)] at u
  exact ⟨r,u⟩

end BOne.Emitter
