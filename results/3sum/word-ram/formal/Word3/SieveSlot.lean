import Word3.SieveCursor

/-! The tentative write is always safe. There are strictly fewer
committed entries than positions before processing the next position. -/
set_option autoImplicit false
namespace Word3.Sieve
open Ram
variable {X : Type} {C : Context X} {N c B : X → ℕ} {x : X} {D : Device}
  {m y u : Store} {s i r : ℕ} {P : (x : X) → Fin (N x) → Bool}

variable (L : Layout C N c B) (P : (x : X) → Fin (N x) → Bool)

def placed (L : Layout C N c B) (P : (x : X) → Fin (N x) → Bool) : Goal (Tour.Index N) :=
  fun j D _ u => (visit L P).stage.ready j D u ∧
    u (B j.1.1+len P j) = (item j.1.2).val ∧ (visit L P).stage.first ≤ (visit L P).stage.fence j

theorem place_one : Does (visit L P).stage (fun _ => 0) (placed L P) := by
  have e := inside L P
  have ok {j D m} (h : (visit L P).stage.ready j D m) :
      B j.1.1+len P j < D.words :=
    (Nat.add_lt_add_left (len_lt P j) _).trans_le (L.high h.1.ready)
  have z := Does.write ((e.nat L.base).add (len_read L P)) ((item_read L P).linear (fun _ => 0)) ok
  apply z.imp_room
  intro j D m y h hs hw
  let a := B j.1.1+len P j
  let entry := ((item j.1.2).val:ℤ)
  let n := set m a entry
  have hl := L.lower h.1.ready
  obtain ⟨hc,hb,_⟩ := control L P h hs
  have wide : (visit L P).stage.fence j ≤ a := hl.trans
    (hb.le.trans (Nat.le_add_right ..))
  have hi := len_lt P j
  have hr : (visit L P).stage.ready j D n := by
    refine ⟨⟨L.stable h.1.ready ?_,?_,?_,?_⟩,?_,?_⟩
    · intro i _ h'
      exact set_ne _ _ (by unfold a;omega)
    · intro i g ne sep
      exact (set_ne _ _ (by unfold a;omega)).trans (h.1.frame i g ne sep)
    · exact (set_ne _ _ (by unfold a;omega)).trans h.1.cursor
    · apply h.1.list.write
      intro t ht
      change t < len P j at ht
      exact set_ne _ _ (by unfold a;omega)
    · exact (set_ne _ _ (show C.first ≠ a by unfold a;omega)).trans h.2.1
    · exact (set_ne _ _ (show C.first+1 ≠ a by unfold a;omega)).trans h.2.2
  exact ⟨(visit L P).stage.stable hr hw,(hw _ (.inr wide)).trans (set_same ..),hs⟩

def Local (C : Context X) (P : (x : X) → Fin (N x) → Bool) : Prop :=
  ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
      Tests E (fun y => P (π y) (j y) = true)

def future (P : (x : X) → Fin (N x) → Bool) (j : Tour.Index N) :=
  (initial (P j.1.1) j.1.2.val).length

theorem before_commit (h : Local C P) :
    NatFast (visit L P).stage (future P) := by
  have test := h (inside L P) (fun j => item j.1.2) (item_read L P)
  apply ((len_read L P).add test).change
  intro j
  unfold future len
  rw [initial_step _ j.1.2]
  cases hv : P j.1.1 (item j.1.2) <;> simp [boolNat,hv]

end Word3.Sieve
