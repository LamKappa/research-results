import BOne.RepeatState

/-! The pass code is called at the upper part of the band.
The caller copies the result to the lower part before decrementing. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace BOne.Arrays.Iter
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {N M S B : X → ℕ} {T : X → ℕ → ℕ}
  {f : (x : X) → ℕ → Fin (M x) → ℤ}

def Safe (C : Context X) (N : X → ℕ) {M : X → ℕ}
    (f : (x : X) → ℕ → Fin (M x) → ℤ) : Prop :=
  ∃ d, ∀ x i, i ≤ N x → ∀ j, (f x i j).natAbs ≤ (C.n x+2)^d

def Step (C : Context X) (N S : X → ℕ) (T : X → ℕ → ℕ)
    {M : X → ℕ} (f : (x : X) → ℕ → Fin (M x) → ℤ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ i : (y : Y) → Fin (N (π y)), NatFast E (fun y => (i y).val) →
      Fill.Local E (M ∘ π) (fun y => f (π y) ((i y).val+1)) →
      Can E (S ∘ π) (fun y => T (π y) (i y).val) (N:=M ∘ π) (fun y => f (π y) (i y).val)

variable (g : Fill.Free C B (area M S))

theorem carry (g : Fill.Free C B (area M S))
    (hb : NatFast C B) (hm : NatFast C M) (h : Safe C N f) :
    Does (holding (bare C N) (work B M) (value N f)) (M ∘ proj N)
      (Fill.Done (holding (bare C N) (work B M) (value N f)) (B ∘ proj N) (value N f)) := by
  have room := keep_free (value N f) (output N g) (fun _ => .inl le_rfl)
  have e := (forget_bare (C:=C) N).chain (forget _ (work B M) (value N f))
  have sm : Small (bare C N) (value N f) := by
    obtain ⟨d,hd⟩ := h
    exact ⟨d,fun j => hd _ _ j.1.2.isLt.le⟩
  have p := forget_bare (C:=C) N
  exact Fill.start room (e.nat hb) (e.nat hm) (from_hold sm ((p.nat hb).add (p.nat hm)))

theorem advance (g : Fill.Free C B (area M S))
    (room : ∀ {x D m}, C.ready x D m → C.first+2 ≤ C.fence x)
    (hb : NatFast C B) (hn : NatFast C N) (hm : NatFast C M) (hs : ∀ x, M x ≤ S x)
    (h : Safe C N f) (step : Step C N S T f) :
    Does (turn N g f).stage (Tour.paid N (fun x i => T x i + M x)) (turn N g f).next := by
  have e := inside N g f
  have src : Small (turn N g f).stage (old N f) := by
    obtain ⟨d,hd⟩ := h
    exact ⟨d,fun j => hd _ _ j.1.2.isLt⟩
  have read : Fill.Local (turn N g f).stage (M ∘ proj N) (old N f) := see N g f hb src
  have base : NatFast (turn N g f).stage (work B M) := (e.nat hb).add (e.nat hm)
  have band := workspace N g f room
  have cmd := step e (fun j => j.1.2) ((turn N g f).index hn.word) read
    (turn N g f).stage.self base band
  refine Does.seq cmd (carry g hb hm h) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro j D m y _ a
    obtain ⟨l,u⟩ := band.place a.1
    exact ⟨a.1.1.data,l,(Nat.add_le_add_left (hs _) _).trans u,a.2.2⟩
  · intro j D m y z _ a c
    have r : State C B S f j.1.1 D j.2 (j.1.2.val+1) y := a.1.1
    have keep : Fill.Frame (bare C N) (B ∘ proj N) (M ∘ proj N) j y z := c.2.1
    have lo := (room r.data).trans (g.place r.data).1
    refine ⟨⟨c.1.1,?_,c.2.2⟩,
      (keep C.first (.inl (Nat.lt_add_of_pos_right (by decide))) (.inl
        (show C.first < B j.1.1 by omega))).trans a.1.2.1,
      (keep (C.first+1) (.inl (Nat.lt_succ_self _)) (.inl
        (show C.first+1 < B j.1.1 by omega))).trans a.1.2.2⟩
    intro k l t
    have l' : k < C.first+2 ∨ C.fence j.1.1 ≤ k :=
      l.imp_left fun v => v.trans_le (Nat.le_add_right ..)
    have t' : k < B j.1.1 ∨ B j.1.1+M j.1.1 ≤ k :=
      t.imp_right fun v => (Nat.add_le_add_left (Nat.le_add_right ..) _).trans v
    exact (keep k l' t').trans (r.frame k l t)

end BOne.Arrays.Iter
