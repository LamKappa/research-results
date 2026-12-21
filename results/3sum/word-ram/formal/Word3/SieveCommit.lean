import Word3.SieveSlot

set_option autoImplicit false
namespace Word3.Sieve
open Ram
variable {X : Type} {C : Context X} {N c B : X → ℕ} {x : X} {D : Device}
  {m y u : Store} {s i r : ℕ} {P : (x : X) → Fin (N x) → Bool}

variable (L : Layout C N c B) (P : (x : X) → Fin (N x) → Bool)

theorem next (h : Local C P) : Does (visit L P).stage (fun _ => 0) (visit L P).next := by
  have e := inside L P
  have ok {j D m} (h : (visit L P).stage.ready j D m) :
      c j.1.1 < D.words := (L.split _).trans_le
    ((Nat.le_add_right ..).trans (L.high h.1.ready))
  have z := Does.write (e.nat L.count) ((before_commit L P h).linear (fun _ => 0)) ok
  apply Does.seq (place_one L P) z (fun _ => rfl) (fun _ => rfl) (fun _ g => g.1)
  intro j D m y u _ r q
  have t := r.1
  have hl := L.lower t.1.ready
  obtain ⟨hc,hb,_⟩ := control L P t r.2.2
  let n := set y (c j.1.1) (future P j)
  have data : C.ready j.1.1 D n := L.stable t.1.ready (fun i hi _ => set_ne _ _ hi)
  have change : Keep n u (C.first+2) (C.fence j.1.1) := q
  refine ⟨⟨C.stable data (change.expand (by omega) le_rfl),?_,?_,?_⟩,?_,?_⟩
  · intro i hi ne outside
    have up : i < C.first+2 ∨ C.fence j.1.1 ≤ i :=
      hi.imp_left (fun h => h.trans_le (by omega))
    exact (change i up).trans ((set_ne _ _ ne).trans (t.1.frame i hi ne outside))
  · exact (change _ (.inr hl)).trans (set_same ..)
  · have f (i : ℕ) : u (B j.1.1+i) = y (B j.1.1+i) :=
      (change _ (.inr (by omega))).trans (set_ne _ _ (by omega))
    have pre := t.1.list.write (u:=u) (fun i _ => f i)
    change At u (B j.1.1) (initial (P j.1.1) j.1.2.val)
    rw [initial_step _ j.1.2]
    split
    · exact pre.push ((f _).trans r.2.1)
    · rw [List.append_nil];exact pre
  · exact (change C.first (.inl (by omega))).trans ((set_ne _ _ (by omega)).trans t.2.1)
  · exact (change (C.first+1) (.inl (by omega))).trans ((set_ne _ _ (by omega)).trans t.2.2)

structure Done (C : Context X) (c B : X → ℕ) {N : X → ℕ}
    (P : (x : X) → Fin (N x) → Bool) (x : X) (D : Device) (m u : Store) : Prop where
  ready : C.ready x D u
  frame : Guard C N c B x m u
  count : u (c x) = ((List.finRange (N x)).filter (P x)).length
  data : At u (B x) ((List.finRange (N x)).filter (P x))

include L in
theorem compact (h : Local C P) : Does C N (Done C c B P) := by
  have ok {x D m} (hr : C.ready x D m) : c x < D.words :=
    (L.split x).trans_le ((Nat.le_add_right ..).trans (L.high hr))
  have init := Does.write L.count ((Fast.const C 0).linear (fun _ => 0)) ok
  have run := (visit L P).fixed (L:=fun _ => 0) ((clean_read L).nat L.n) (next L P h)
  have r : Does (clean L) N (fun x D m => State C c B P x D m 0) :=
    run.widen (fun _ => by simp)
  apply Does.widen (L:=fun x => 0+N x) _ (fun _ => by simp)
  apply Does.seq init r (fun _ => rfl) (fun _ => rfl)
  · intro x D m y a b
    have e := L.stable (y:=set m (c x) 0) a (fun _ ne _ => set_ne _ _ ne)
    exact ⟨C.stable e b,(b _ (.inr (L.lower a))).trans (set_same ..)⟩
  · intro x D m y u _ b a
    refine ⟨a.ready,?_,?_,?_⟩
    · intro j hj ne h₁
      exact (a.frame j hj ne h₁).trans ((b j hj).trans (set_ne _ _ ne))
    · simpa only [initial_all] using a.cursor
    · simpa only [initial_all] using a.list

end Word3.Sieve
