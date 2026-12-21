import Word3.SieveList
set_option autoImplicit false
namespace Word3.Sieve
open Ram
variable {X : Type} {C : Context X} {N c B : X → ℕ} {x : X} {D : Device}
  {m y u : Store} {s i r : ℕ} {P : (x : X) → Fin (N x) → Bool}

variable (L : Layout C N c B) (P : (x : X) → Fin (N x) → Bool)

def clean (L : Layout C N c B) : Context X where
  n := C.n
  first := C.first
  fence := C.fence
  ready x D m := C.ready x D m ∧ m (c x) = 0
  stable := fun ⟨a,b⟩ h => ⟨C.stable a h,(h _ (.inr (L.lower a))).trans b⟩

theorem clean_read (L : Layout C N c B) : Embeds (clean L) C id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun g => g.1⟩

def visit (L : Layout C N c B) (P : (x : X) → Fin (N x) → Bool) : Tour (clean L) N where
  state := State C c B P
  change := by
    intro x D m i y z h k
    have hc := L.lower h.ready
    have hb := hc.trans (L.split x).le
    exact ⟨C.stable h.ready k,fun j l a b => (k _ l).trans (h.frame j l a b),
      (k _ (.inr hc)).trans h.cursor,h.list.write (fun i _ => k _ (.inr
        (hb.trans (Nat.le_add_right ..))))⟩
  start := by
    intro x D m y h k
    refine ⟨C.stable h.1 k,fun j l _ _ => k j l,?_,?_⟩
    · rw [initial_nil]
      exact (k _ (.inr (L.lower h.1))).trans h.2
    · rw [initial_nil];intro i hi;simp at hi

theorem inside (L : Layout C N c B) (P : (x : X) → Fin (N x) → Bool) :
    Embeds (visit L P).stage C (fun j => j.1.1) :=
  ⟨fun _ => rfl,by change C.first ≤ C.first+2;omega,fun _ => rfl,fun h => h.1.ready⟩

def len (P : (x : X) → Fin (N x) → Bool) (j : Tour.Index N) :=
  (initial (P j.1.1) (j.1.2.val+1)).length

theorem len_lt (P : (x : X) → Fin (N x) → Bool) (j : Tour.Index N) :
    len P j < N j.1.1 :=
  (initial_size _ _).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt j.1.2.isLt) (Nat.succ_pos _))

theorem len_read (L : Layout C N c B) (P : (x : X) → Fin (N x) → Bool) :
    NatFast (visit L P).stage (len P) := by
  have e := inside L P
  apply (e.nat L.count).load
  · intro j D m h
    have t := L.high (e.ready h)
    exact ⟨(L.split _).trans_le ((Nat.le_add_right ..).trans t),h.1.cursor⟩
  · exact (e.bound L.n.word).of_le (fun j => (len_lt P j).le)

theorem item_read (L : Layout C N c B) (P : (x : X) → Fin (N x) → Bool) :
    NatFast (visit L P).stage (fun j => (item j.1.2).val) :=
  ((inside L P).nat L.n).sub (((visit L P).index L.n.word).add (NatFast.const _ 1))

theorem control {j : Tour.Index N} (h : (visit L P).stage.ready j D m)
    (hs : (visit L P).stage.first ≤ (visit L P).stage.fence j) :
    C.first+2 ≤ c j.1.1 ∧ c j.1.1 < B j.1.1 ∧ B j.1.1+len P j < D.words :=
  ⟨hs.trans (L.lower h.1.ready),L.split _,
    (Nat.add_lt_add_left (len_lt P j) _).trans_le (L.high h.1.ready)⟩

end Word3.Sieve
