import Word3.Fill

/-! Initialize a fixed list of control words, possibly at computed
addresses. The list never contains preloaded input answers. -/
set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C E H : Context X} {x : X} {D : Device} {m u v : Store}
    {a b k w n : ℕ} {L N F : X → ℕ}

structure Stamp (X : Type) where
  place : X → ℕ
  data : X → ℤ

namespace Stamp
variable {r : Stamp X} {l : List (Stamp X)}

def atNat (i f : X → ℕ) : Stamp X := ⟨i,fun x => f x⟩
def reg (i : ℕ) (f : X → ℕ) := atNat (fun _ => i) f

structure Legal (C : Context X) (r : Stamp X) : Prop where
  loc : NatFast C r.place
  data : Fast C r.data
  slot : ∀ {x D m}, C.ready x D m → r.place x < D.words
  external : ∀ {x D m}, C.ready x D m → r.place x < C.first ∨ C.fence x ≤ r.place x
  immune : ∀ {x D m}, C.ready x D m → C.ready x D (set m (r.place x) (r.data x))

def Ready (C : Context X) (l : List (Stamp X)) := ∀ r ∈ l, Legal C r
def Separate (l : List (Stamp X)) := ∀ x, (l.map (fun r => r.place x)).Nodup

structure Put (C : Context X) (l : List (Stamp X)) (x : X) (D : Device)
    (m u : Store) : Prop where
  ready : C.ready x D u
  cells : ∀ r ∈ l, u (r.place x) = r.data x
  frame : ∀ i, i < C.first ∨ C.fence x ≤ i → (∀ r ∈ l, i ≠ r.place x) → u i = m i

theorem single (h : Legal C r) : Does C (fun _ => 0) (Put C [r]) := by
  apply (Does.write h.loc (h.data.linear _) h.slot).imp
  intro x D m u hx p
  refine ⟨C.stable (h.immune hx) p,?_,?_⟩
  · intro a ha
    rw [List.mem_singleton] at ha
    subst a
    exact (p _ (h.external hx)).trans (set_same ..)
  · exact fun i hi f => (p _ hi).trans (set_ne _ _ (f r (by simp)))

theorem run (h : Ready C l) (sep : Separate l) : Does C (fun _ => 0) (Put C l) := by
  induction l with
  | nil =>
    refine ⟨.skip,0,0,0,?_⟩
    intro x D m r
    exact ⟨m,_,.skip,by simp [charge],r.data,by simp,fun _ _ _ => rfl⟩
  | cons r l ih =>
    have a := h r (by simp)
    have b := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      (fun x => (List.nodup_cons.mp (sep x)).2)
    apply Does.seq (single a) b (fun _ => rfl) (fun _ => rfl) (fun _ t => t.ready)
    intro x D m y z hx u v
    refine ⟨v.ready,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|g
      · have ne (s : Stamp X) (hs : s ∈ l) : t.place x ≠ s.place x :=
          fun eq => (List.nodup_cons.mp (sep x)).1 (List.mem_map.mpr ⟨s,hs,eq.symm⟩)
        exact (v.frame _ (a.external hx) ne).trans (u.cells t (by simp))
      · exact v.cells t g
    · intro i hi f
      exact (v.frame i hi fun t h => f t (List.mem_cons_of_mem _ h)).trans
        (u.frame i hi fun t h => f t (by simp only [List.mem_singleton] at h;subst t;simp))

end Stamp

structure Reserved (C : Context X) (low : ℕ) : Prop where
  room : low ≤ C.first
  data : ∀ {x D m u}, C.ready x D m → (∀ i ≥ low, u i = m i) → C.ready x D u
  available : ∀ {x D m}, C.ready x D m → low ≤ D.words

theorem Reserved.legal (r : Reserved C a) (hi : b < a) (h : NatFast C F) :
    Stamp.Legal C (Stamp.reg b F) :=
  ⟨NatFast.const C b,h,fun t => hi.trans_le (r.available t),
    fun _ => .inl (hi.trans_le r.room),
    fun t => r.data t (fun j hj => set_ne _ _ (show j ≠ b by omega))⟩

end Word3.Ram
