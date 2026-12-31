import BOne.Scatter

/-! Outer loops cost the sum of the actual body costs. Their
accumulator is shared with the body. No postulated vector write
and no scan per individual update are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N M S T W L : X → ℕ} {f g a : (x : X) → Fin (M x) → ℤ}

namespace Deposit
open Iter
variable {u : (x : X) → Fin (N x) → Fin (M x) → ℤ}
    {fee : (x : X) → Fin (N x) → ℕ}

def Jobs (C : Context X) (S : X → ℕ) {M N : X → ℕ}
    (fee : (x : X) → Fin (N x) → ℕ) (u : (x : X) → Fin (N x) → Fin (M x) → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ i : (y : Y) → Fin (N (π y)), NatFast E (fun y => (i y).val) →
      Adds E (S ∘ π) (fun y => fee (π y) (i y)) (M:=M ∘ π) (fun y => u (π y) (i y))

theorem Jobs.modest (h : Jobs C S fee u) (n : NatFast C N) : Modest C u := by
  let V := fun (_ : X) (_ : ℕ) => (0:ℤ)
  obtain ⟨k,hk⟩ := (h (Counter.down C N V C.first le_rfl) Sigma.snd
    (Counter.index n.word V C.first le_rfl)).word
  exact ⟨k,fun x i j => hk ⟨x,i⟩ j⟩

def previous {M N : X → ℕ} (a : (x : X) → Fin (M x) → ℤ)
    (u : (x : X) → Fin (N x) → Fin (M x) → ℤ)
    (x : X) (k : ℕ) (j : Fin (M x)) := a x j + later u x k j

theorem safe (n : NatFast C N) (ma : Small C a) (mu : Modest C u) :
    Safe C N (previous a u) := by
  obtain ⟨i,h⟩ := ma
  obtain ⟨k,r⟩ := mu.safe n
  exact ⟨i+k+1,fun x t lt j =>
    (Int.natAbs_add_le ..).trans (plus_bound (size_two _) (h x j) (r x t lt j))⟩

def mode (C : Context X) (N : X → ℕ) : Context (Tour.Index N) where
  n j := C.n j.1.1
  first := C.first+2
  fence j := C.fence j.1.1
  ready j D m := C.ready j.1.1 D m ∧ m C.first = (j.1.2.val:ℤ) ∧ m (C.first+1)=1
  stable := by
    rintro j D m y ⟨h,l,r⟩ e
    exact ⟨C.stable h (e.expand (by omega) le_rfl),
      (e _ (.inl (by omega))).trans l,(e _ (.inl (by omega))).trans r⟩

theorem down : Embeds (mode C N) C (proj N) :=
  ⟨fun _ => rfl,Nat.le_add_right ..,fun _ => rfl,fun r => r.1⟩

theorem index (n : NatFast C N) : NatFast (mode C N) (fun i => i.1.2.val) := by
  obtain ⟨k,hk⟩ := n.word
  exact NatFast.reg _ C.first (by simp [mode]) (fun h => h.2.1)
    ⟨k,fun j => j.1.2.isLt.le.trans (hk _)⟩

theorem open_band (g : Fill.Free C B (band M S))
    (room : ∀ {x D m}, C.ready x D m → C.first+2 ≤ C.fence x) :
    Fill.Free (mode C N) (B ∘ proj N) (band (M ∘ proj N) (S ∘ proj N)) := by
  refine ⟨fun r => g.place r.1,?_⟩
  rintro j D m y ⟨h,r,v⟩ k
  have l := (room h).trans (g.place h).1
  exact ⟨g.keep h k,(k _ (.inl (show C.first < B j.1.1 by omega))).trans r,
    (k _ (.inl (show C.first+1 < B j.1.1 by omega))).trans v⟩

end Deposit
end BOne.Arrays
