import Word3.ColumnCompile
import Word3.TourRun

/-!
Serial production of many equal-length columns without retaining the
scratch for earlier invocations. The producer writes one addressed
column, while previously committed columns and caller-selected cells
are protected. The tour counter and the tape remain physical.
-/
set_option autoImplicit false
namespace Word3.Columns
open Word3.Ram

variable {X : Type} {C : Context X} {N U col : X → ℕ}

def Protect (C : Context X) (saved : X → ℕ → Prop) (x : X) (m y : Store) :=
  ∀ i, i < C.first ∨ (C.fence x ≤ i ∧ saved x i) → y i = m i

structure Producer (C : Context X) (N U col : X → ℕ) where
  spec : (x : X) → Fin (N x) → Store → Prop
  saved : X → ℕ → Prop
  above : ∀ {x D y}, C.ready x D y → C.fence x ≤ col x
  nearby : ∀ {x i y z}, spec x i y →
    (∀ k < U x, z (col x+i.val*U x+k) = y (col x+i.val*U x+k)) → spec x i z

namespace Producer
variable (P : Producer C N U col)

structure Part (x : X) (D : Device) (m : Store) (k : ℕ) (y : Store) : Prop where
  data : C.ready x D y
  frame : Protect C P.saved x m y
  done : ∀ i : Fin (N x), k ≤ i.val → P.spec x i y

def tour : Tour C N where
  state := P.Part
  change := by
    intro x D m k y z h hf
    refine ⟨C.stable h.data hf,?_,?_⟩
    · intro i hi
      exact (hf _ (by rcases hi with hi|hi;exact .inl hi;exact .inr hi.1)).trans (h.frame i hi)
    · intro i hi
      apply P.nearby (h.done i hi)
      intro j _
      exact hf _ (.inr ((P.above h.data).trans (by omega)))
  start := by
    intro x D m y h hf
    refine ⟨C.stable h hf,?_,fun i hi => False.elim (Nat.not_le.mpr i.isLt hi)⟩
    intro i hi
    exact hf _ (by rcases hi with hi|hi;exact .inl hi;exact .inr hi.1)

theorem inside : Embeds P.tour.stage C (fun j => j.1.1) :=
  P.tour.inside (fun h => h.data)

def site (j : Tour.Index N) := col j.1.1 + j.1.2.val * U j.1.1

def later (x : X) (i : Fin (N x)) (k : ℕ) :=
  col x + (i.val+1)*U x ≤ k ∧ k < col x + N x * U x

def savedDuring (j : Tour.Index N) (k : ℕ) :=
  P.saved j.1.1 k ∨ later (col:=col) (U:=U) j.1.1 j.1.2 k

def Step : Goal (Tour.Index N) :=
  fun j D r y => C.ready j.1.1 D y ∧ P.spec j.1.1 j.1.2 y ∧
    Protect P.tour.stage P.savedDuring j r y

def Complete : Goal X :=
  fun x D r y => C.ready x D y ∧ Protect C P.saved x r y ∧ ∀ i, P.spec x i y

theorem advance {D : Device} {r y : Store} {j : Tour.Index N}
    (h : P.tour.stage.ready j D r) (s : P.Step j D r y) :
    P.tour.next j D r y := by
  rcases j with ⟨⟨x,i⟩,m⟩
  change P.Part x D m (i.val+1) r ∧ r C.first = (i.val:ℤ) ∧ r (C.first+1)=1 at h
  obtain ⟨hd,hs,hf⟩ := s
  change ∀ k, k < C.first+2 ∨ (C.fence x ≤ k ∧
    (P.saved x k ∨ later (col:=col) (U:=U) x i k)) → y k = r k at hf
  refine ⟨⟨hd,?_,?_⟩,(hf _ (.inl (by omega))).trans h.2.1,(hf _ (.inl (by omega))).trans h.2.2⟩
  · intro k hk
    apply Eq.trans _ (h.1.frame k hk)
    rcases hk with hk|hk
    · exact hf _ (.inl (by omega))
    exact hf _ (.inr ⟨hk.1,.inl hk.2⟩)
  · intro l hl
    change i.val ≤ l.val at hl
    by_cases e : l=i
    · subst l; exact hs
    have hlt : i.val+1 ≤ l.val := Nat.lt_of_le_of_ne hl (fun q => e (Fin.ext q.symm))
    apply P.nearby (h.1.done l hlt)
    intro k hk
    have hlo := Nat.mul_le_mul_right (U x) hlt
    have hhi := Kron.block_lt (show l.val < N x from l.isLt) hk
    have hbase := P.above h.1.data
    exact hf _ (.inr ⟨by omega,.inr ⟨by omega,by omega⟩⟩)

theorem run {L : X → ℕ} (hn : NatFast C N)
    (step : Does P.tour.stage (fun j => L j.1.1) P.Step) :
    Does C (fun x => N x*(L x+1)) P.Complete := by
  apply (P.tour.fixed (L:=L) hn (step.imp (fun h s => P.advance h s))).imp
  exact fun _ e => ⟨e.data,e.frame,fun i => e.done i (Nat.zero_le _)⟩

end Producer
end Word3.Columns
