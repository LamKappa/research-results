import BOne.AxisSeries

/-! The variable tail prefix is padded once before it is split into
the two descriptor words. This respects the exact transposition of
the coordinates in the original encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8400
noncomputable section
namespace BOne.Window
open Word3 Word3.Ram BOne.Seven BOne.Size
variable {p a b m : ℕ}
variable {Y : Type} [AddCommGroup Y]

def recast (e : a=b) (V : Rank.Dig p b ≃+ Y) : Rank.Dig p a ≃+ Y := by
  rw [e]
  exact V

theorem recast_eval (e : a=b) (V : Rank.Dig p b ≃+ Y) (x : Rank.Dig p a) :
    recast e V x = V (Series.resize e x) := by
  subst b
  rfl

theorem axis_eq (m s : ℕ) :
    Size.rest m s = colorBits*m*s+tailBits*m*s := by
  unfold Size.rest;rw [←Nat.add_mul,←Nat.add_mul];rfl

theorem parts (m s : ℕ) (x : Rank.Dig p (Size.rest m s)) :
    let u := divide p (colorBits*m*s) (tailBits*m*s) (Series.resize (axis_eq m s) x)
    paintAxis p m s x =
      ((flatten p (colorBits*m) s).symm u.1,(flatten p (tailBits*m) s).symm u.2) :=
  recast_eval (axis_eq m s) ((divide p _ _).trans
    ((flatten p _ _).symm.prodCongr (flatten p _ _).symm)) x

variable [hp : Fact p.Prime]
variable {X : Type} {C : Context X} {s : X → ℕ}

theorem paint_series (h : Width C s)
    {v : (x : X) → Rank.Dig p (Size.rest m (s x))} (t : Series C v) :
    Series C (N:=s) (fun x => (paintAxis p m (s x) (v x)).1) ∧
      Series C (N:=s) (fun x => (paintAxis p m (s x) (v x)).2) := by
  have e := join_two (a:=fun x => colorBits*m*s x) (b:=fun x => tailBits*m*s x)
    (fun x => axis_eq m (s x)) t (h.left (colorBits*m)).read
  refine ⟨(split_series h.read e.1).change ?_,(split_series h.read e.2).change ?_⟩
  · exact fun x => (congrArg Prod.fst (parts m (s x) (v x))).symm
  · exact fun x => (congrArg Prod.snd (parts m (s x) (v x))).symm

variable {κ k w U cut : ℕ} {T : Setup.Rig κ p m k}
variable {π : X → Board T w U cut} (e : Embeds C (Board.ctx T w U cut) π)

include e in
theorem paint_word {d : X → ℕ} (h : NatFast C d) (v : ∀ x, d x < p^(π x).r.c) :
    Series C (N:=fun x => (π x).r.depth) (fun x => ((π x).r.tint (d x)).1) ∧
      Series C (N:=fun x => (π x).r.depth) (fun x => ((π x).r.tint (d x)).2) := by
  have z := (Board.repeatCount (T:=T) (w:=w) (U:=U) (cut:=cut)).pull e
  have u := (Board.sizes (T:=T) (w:=w) (U:=U) (cut:=cut)).2.2.pull e
  exact paint_series (m:=m) z (zero_extend (fun x => (π x).r.tail) u.read (from_word u h v))

end BOne.Window
