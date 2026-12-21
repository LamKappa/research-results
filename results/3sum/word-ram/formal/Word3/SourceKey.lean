import Word3.IndexBuild
import Word3.RawFields

/-! Shifted signed keys and physical records derived from the input. -/
set_option autoImplicit false
namespace Word3.Source
open Ram Carry Grouped Trie Trie.Model
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ h : ℕ} {N B s : X → ℕ} {v f : (x : X) → Fin (N x) → ℤ}

def depth (κ n : ℕ) := (κ+2)*bits n

theorem code_width {a : ℤ} {n : ℕ} (ha : a.natAbs ≤ n^κ) :
    shifted (n^κ) a < 2^depth κ n := by
  have hn : n+2 < 2^bits n := (Nat.log2_lt (by omega : n+2≠0)).mp (by unfold bits;omega)
  have t : 2*n^κ ≤ (n+2)^(κ+2) := by
    rw [Nat.pow_add,mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      ((by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left (size_two n) _))
  unfold depth
  rw [Nat.mul_comm,pow_mul]
  exact (shifted_bound ha).trans_lt (t.trans_lt (Nat.pow_lt_pow_left hn (by omega)))

theorem depth_read (κ : ℕ) (n : NatFast C C.n) :
    Width C (fun x => depth κ (C.n x)) :=
  (Width.left (N:=fun x => bits (C.n x)) ⟨n.bits,⟨1,by simp⟩⟩ (κ+2))

structure Column (C : Context X) (κ : ℕ) {N : X → ℕ}
    (v : (x : X) → Fin (N x) → ℤ) : Prop where
  scale : NatFast C C.n
  count : NatFast C N
  short : ∀ x, N x ≤ C.n x
  item : Fill.Local C N v
  bound : ∀ x i, (v x i).natAbs ≤ C.n x ^ κ

theorem shifted_read {a : X → ℤ} {M : X → ℕ}
    (g : Fast C a) (h : NatFast C M) (ok : ∀ x, (a x).natAbs ≤ M x) :
    NatFast C (fun x => shifted (M x) (a x)) :=
  (g.add h).change fun x => (shifted_eq (ok x)).symm

def codes (κ : ℕ) (C : Context X) {N : X → ℕ}
    (v : (x : X) → Fin (N x) → ℤ) (x : X) := key (C.n x ^ κ) (v x)

theorem Column.valid (u : Column C κ v) (x : X) (i : ℕ) (hi : i < N x) :
    codes κ C v x i < 2^depth κ (C.n x) := by
  unfold codes key
  rw [Instance.pad,dite_eq_left hi]
  exact code_width (u.bound x _)

theorem Column.code (u : Column C κ v) (e : Embeds E C π)
    {i : Y → ℕ} (hi : NatFast E i) (small : ∀ y, i y < N (π y)) :
    NatFast E (fun y => codes κ C v (π y) (i y)) := by
  have h₁ := u.item e (fun y => ⟨i y,small y⟩) hi
  have h₂ := e.nat (u.scale.pow κ)
  apply (shifted_read h₁ h₂ (fun _ => u.bound _ _)).change
  intro y
  simp [codes,key,Instance.pad,small]

def rawFirst (_x : X) (_i : ℕ) : ℤ := 0

theorem Column.primary (u : Column C κ v) :
    Model.Data C false (fun x => depth κ (C.n x)) N (codes κ C v) rawFirst 1 := by
  refine ⟨?_,u.valid,?_⟩
  · intro Y E π e j hj h
    exact ⟨u.code e hj h,Fast.change (hj.add (NatFast.const E 1))
      (fun y => by simp [payload])⟩
  · intro x i hi
    have hh := u.short x
    simp [payload];omega

theorem Column.sums (u : Column C κ v) (work : Fill.Local C N f)
    (h : ℕ) (bound : ∀ x i, (f x i).natAbs ≤ (C.n x+2)^h) :
    Model.Data C true (fun x => depth κ (C.n x)) N (codes κ C v)
      (fun x => Instance.pad (f x)) h := by
  refine ⟨?_,u.valid,?_⟩
  · intro Y E π e j hj h
    refine ⟨u.code e hj h,(work e (fun y => ⟨j y,h y⟩) hj).change ?_⟩
    intro y;simp [payload,Instance.pad,h]
  · intro x i hi
    simp only [payload,↓reduceIte,Instance.pad,dite_eq_left hi]
    exact bound _ _

end Word3.Source
