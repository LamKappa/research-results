import Word3.SeriesJoin

/-! Expose the two regroupings at the level of single digit
coordinates. The casts account only for equivalent lengths. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Axes
open Word3.Ram
variable {p m a u v w : ℕ}

def capH (p m : ℕ) := Nat.clog p (2^(242560*(25*m)))
def capA (p m : ℕ) := Nat.clog p (2^(71104*(25*m)))
def capT (p m : ℕ) := Nat.clog p (2^(39328*(25*m)))
def capJ (p m : ℕ) := Nat.clog p (2^(143200*(25*m)))

theorem high_eq (p m a : ℕ) :
    highRows p m a = directRows p m a + a * (capH p m + capA p m) := by
  unfold highRows directRows Scale.prefixRows Scale.len capH capA
  rw [show 242560*(25*m) = Scale.Head*m by unfold Scale.Head;ring,
      show 71104*(25*m) = Scale.End*m by unfold Scale.End;ring]
  ring

theorem band_eq (p m a : ℕ) :
    lowRows p m a = a*(capT p m + capJ p m) := by
  unfold lowRows Scale.bandRows Scale.len capT capJ
  rw [show 39328*(25*m) = Scale.Tag*m by unfold Scale.Tag;ring,
      show 143200*(25*m) = Scale.Rest*m by unfold Scale.Rest;ring]
  ring

def merge (p d a u v : ℕ) :=
  (parts p d (a*(u+v))).trans ((AddEquiv.refl _).prodCongr (grouped p a u v))

def move {α : Type} [AddCommGroup α] {i j : ℕ}
    (eq : i=j) (f : Direct p j ≃+ α) : Direct p i ≃+ α := by rw [eq];exact f

theorem move_fwd {α : Type} [AddCommGroup α] {i j : ℕ}
    (eq : i=j) (f : Direct p j ≃+ α) (x : Direct p i) :
    move eq f x = f (Series.resize eq x) := by subst i;rfl

theorem move_inv {α : Type} [AddCommGroup α] {i j : ℕ}
    (eq : i=j) (f : Direct p j ≃+ α) (x : α) :
    (move eq f).symm x = Series.resize eq.symm (f.symm x) := by subst i;rfl

theorem high_formula (p m a : ℕ) :
    highMap p m a = move (high_eq p m a) (merge p (directRows p m a) a (capH p m) (capA p m)) :=
  rfl

theorem band_formula (p m a : ℕ) :
    bandMap p m a = move (band_eq p m a) (grouped p a (capT p m) (capJ p m)) :=
  rfl

end Word3.Probe.Axes
