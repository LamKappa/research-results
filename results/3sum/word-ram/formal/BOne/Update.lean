import Word3.Fill

/-! A reusable charged scan. Each iteration updates exactly one array
slot. The next value is computed by a program on the live state.
Adapted from the contiguous writer in Word3/Span and Word3/Fill. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace BOne.Update
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {N M B : X → ℕ}

structure Schedule (N M : X → ℕ) where
  atSlot : (x : X) → Fin (N x) → Fin (M x)
  row : (x : X) → ℕ → Fin (M x) → ℤ
  other : ∀ x i j, j ≠ atSlot x i → row x i.val j = row x (i.val+1) j

namespace Schedule
variable (S : Schedule N M) (F : Fill.Free C B M)

def empty (x : X) := S.row x (N x)
def last (x : X) := S.row x 0
def place (j : Tour.Index N) := S.atSlot j.1.1 j.1.2
def old (j : Tour.Index N) := S.row j.1.1 (j.1.2.val+1) (S.place j)
def value (j : Tour.Index N) := S.row j.1.1 j.1.2.val (S.place j)

def initial (C : Context X) (B : X → ℕ) (S : Schedule N M)
    (F : Fill.Free C B M) : Context X where
  n := C.n
  first := C.first
  fence := C.fence
  ready x D m := C.ready x D m ∧ Fill.Installed m (B x) (S.empty x)
  stable := by
    rintro x D y z ⟨h,g⟩ e
    have a := (F.place h).1
    exact ⟨C.stable h e,fun i => (e _ (.inr (by omega))).trans (g i)⟩

structure State (C : Context X) (B : X → ℕ) (S : Schedule N M)
    (x : X) (D : Device) (m : Store) (i : ℕ) (y : Store) : Prop where
  data : C.ready x D y
  frame : Fill.Frame C B M x m y
  table : Fill.Installed y (B x) (S.row x i)

def scan (S : Schedule N M) (F : Fill.Free C B M) : Tour (initial C B S F) N where
  state := State C B S
  change := by
    intro x D m i y z h e
    have l := (F.place h.data).1
    change Keep y z C.first (C.fence x) at e
    exact ⟨C.stable h.data e,fun j hj ht => (e _ hj).trans (h.frame j hj ht),
      fun j => (e _ (.inr (by omega))).trans (h.table j)⟩
  start := by
    rintro x D m y ⟨h,t⟩ e
    have l := (F.place h).1
    change Keep m y C.first (C.fence x) at e
    exact ⟨C.stable h e,fun j hj _ => e _ hj,fun i => (e _ (.inr (by omega))).trans (t i)⟩

def stage := (S.scan F).stage
theorem inside : Embeds (S.stage F) C (fun j => j.1.1) :=
  ⟨fun _ => rfl,Nat.le_add_right ..,fun _ => rfl,fun h => h.1.data⟩
theorem index (hn : NatFast C N) : NatFast (S.stage F) (fun j => j.1.2.val) :=
  (S.scan F).index hn.word

def loc (B : X → ℕ) (S : Schedule N M) (j : Tour.Index N) := B j.1.1+(S.place j).val

theorem address (hb : NatFast C B) (h : NatFast (S.stage F) (fun j => (S.place j).val)) :
    NatFast (S.stage F) (loc B S) := ((S.inside F).nat hb).add h

theorem within {D : Device} {m : Store} {j : Tour.Index N} (h : (S.stage F).ready j D m) :
    loc B S j < D.words :=
  (Nat.add_lt_add_left (S.place j).isLt _).trans_le (F.place h.1.data).2

theorem load (hb : NatFast C B)
    (h : NatFast (S.stage F) (fun j => (S.place j).val))
    (bound : Bound (S.stage F).n fun j => (S.old j).natAbs) :
    Ram.Fast (S.stage F) S.old :=
  Ram.Fast.load (S.address F hb h) (fun r => ⟨S.within F r,r.1.table _⟩) bound

theorem advance {D : Device} {m y : Store} {j : Tour.Index N}
    (h : (S.stage F).ready j D m)
    (w : Quiet (S.stage F) (fun j m => Ram.set m (loc B S j) (S.value j)) j D m y)
    (lo : C.first+2 ≤ B j.1.1) : (S.scan F).next j D m y := by
  rcases j with ⟨⟨x,i⟩,orig⟩
  let a := S.atSlot x i
  let v := S.row x i.val a
  change State C B S x D orig (i.val+1) m ∧ m C.first = i.val ∧ m (C.first+1) = 1 at h
  change Keep (Ram.set m (B x+a.val) v) y (C.first+2) (C.fence x) at w
  change C.first+2 ≤ B x at lo
  have l := (F.place h.1.data).1
  have k : Keep m (Ram.set m (B x+a.val) v) (B x) (B x+M x) :=
    Keep.store _ _ (by omega) (by omega)
  refine ⟨⟨C.stable (F.keep h.1.data k) (w.expand (by omega) le_rfl),?_,?_⟩,?_,?_⟩
  · intro u hu hv
    exact (w _ (by change u < C.first ∨ C.fence x ≤ u at hu;omega)).trans
      ((k _ hv).trans (h.1.frame u hu hv))
  · intro u
    apply (w _ (.inr (by omega : C.fence x ≤ B x+u.val))).trans
    by_cases e : u = a
    · subst u;exact set_same ..
    · have q : u.val ≠ a.val := fun t => e (Fin.ext t)
      exact (set_ne _ _ (by omega)).trans ((h.1.table u).trans (S.other x i u e).symm)
  · exact (w _ (.inl (by omega : C.first < C.first+2))).trans
      ((set_ne _ _ (by omega)).trans h.2.1)
  · exact (w _ (.inl (by omega : C.first+1 < C.first+2))).trans
      ((set_ne _ _ (by omega)).trans h.2.2)

end Schedule
end BOne.Update
