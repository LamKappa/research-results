import Word3.ArrayRun
import Word3.SieveCommit

/-! A fresh high interval and the seventeen temporary dictionary
    registers. Its subintervals can be allocated sequentially. -/
set_option autoImplicit false
namespace Word3.Resolve
open Ram
variable {X : Type} {C : Context X} {B F G H N : X → ℕ}

structure Area (C : Context X) (B H : X → ℕ) : Prop where
  first : 17 ≤ C.first
  low : ∀ x, 17 ≤ C.fence x ∧ C.fence x ≤ B x
  high : ∀ {x D r}, C.ready x D r → H x ≤ D.words
  stable : ∀ {x D r y}, C.ready x D r → ArrayRun.Frame C B H x r y → C.ready x D y

namespace Area
variable (a : Area C B H)
include a

theorem sub (lo : ∀ x, B x ≤ F x) (hi : ∀ x, G x ≤ H x) : Area C F G := by
  refine ⟨a.first,fun x => ⟨(a.low x).1,(a.low x).2.trans (lo x)⟩,
    fun h => (hi _).trans (a.high h),?_⟩
  intro x D r y hr hk
  exact a.stable hr (fun i i₁ i₂ i₃ => hk i i₁ i₂ (i₃.imp (fun h => h.trans_le (lo x))
    (fun h => (hi _).trans h)))

theorem reserved (order : ∀ x, B x ≤ H x) : Reserved C 17 := by
  refine ⟨a.first,fun h e => a.stable h (fun _ l _ _ => e _ l),?_⟩
  intro x D m h
  exact (a.low x).1.trans ((a.low x).2.trans ((order x).trans (a.high h)))

theorem free (h : ∀ x, B x+N x ≤ H x) : Fill.Free C B N := by
  refine ⟨fun r => ⟨(a.low _).2,(h _).trans (a.high r)⟩,?_⟩
  intro x D r y hr k
  exact a.stable hr (fun _ _ _ e => k _ (e.imp_right ((h x).trans ·)))

theorem sieve (hb : NatFast C B) (hn : NatFast C N) (h : ∀ x, B x+1+N x ≤ H x) :
    Sieve.Layout C N B (fun x => B x+1) := by
  refine ⟨hn,hb,hb.add (NatFast.const _ 1),fun _ => (a.low _).2,
    fun _ => Nat.lt_succ_self _,fun h₀ => (h _).trans (a.high h₀),?_⟩
  intro x D m y hm e
  have ht := h x
  exact a.stable hm (fun _ _ _ hi => e _ (by omega) (by omega))

end Area

def Sifted (B : X → ℕ) {N : X → ℕ} (P : (x : X) → Fin (N x) → Bool)
    (x : X) (u : Store) :=
  let js := (List.finRange (N x)).filter (P x)
  u (B x) = (js.length:ℤ) ∧ Sieve.At u (B x+1) js

theorem sifted_stable {P : (x : X) → Fin (N x) → Bool} (h : ∀ x, B x+1+N x ≤ H x) :
    ArrayRun.Stable B H (Sifted B P) := by
  intro x m u t he
  have ht := h x
  refine ⟨(he _ le_rfl (by omega)).trans t.1,?_⟩
  apply Sieve.At.write t.2
  intro i hi
  have hl := hi.trans_le (List.length_filter_le _ _)
  rw [List.length_finRange] at hl
  exact he _ (by omega) (by omega)

theorem sift (a : Area C B H) (hb : NatFast C B) (hn : NatFast C N)
    (h : ∀ x, B x+1+N x ≤ H x) {P : (x : X) → Fin (N x) → Bool}
    (hp : Sieve.Local C P) : ArrayRun.Run C N B H (Sifted B P) := by
  apply (Sieve.compact (a.sieve hb hn h) P hp).imp
  intro x D r u _ t
  have ht := h x
  exact ⟨t.ready,fun _ _ l o => t.frame _ l (by omega) (by omega),t.count,t.data⟩

end Word3.Resolve
