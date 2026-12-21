import Word3.ProbeRadix
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Explicit bounded key codes and stable storage. A search returns both
the stored count and a list of the original item indices at that key. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Probe
open Finset

structure Codec (V : Type) where
  radix : ℕ
  code : V ↪ Fin radix

namespace Codec
variable {K L I : Type} {n : ℕ}

def width (c : Codec K) := Nat.clog 2 c.radix

def fin (n : ℕ) : Codec (Fin n) := ⟨n,Function.Embedding.refl _⟩

def digit (n : ℕ) [NeZero n] : Codec (ZMod n) :=
  ⟨n,⟨fun x => ⟨x.val,x.val_lt⟩, fun _ _ h => ZMod.val_injective n (congrArg Fin.val h)⟩⟩

def bit : Codec Bool := ⟨2,⟨fun x => if x then 1 else 0, by decide +kernel⟩⟩

def pair (u : Codec K) (v : Codec L) : Codec (K × L) :=
  ⟨u.radix*v.radix,⟨fun x => finProdFinEquiv (u.code x.1,v.code x.2),by
    intro x y h
    obtain ⟨ha,hb⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
    exact Prod.ext (u.code.injective ha) (v.code.injective hb)⟩⟩

def axis (e : Fin n ≃ I) (v : Codec K) : Codec (I → K) :=
  ⟨v.radix^n,⟨fun x => finFunctionFinEquiv (fun i => v.code (x (e i))),by
    intro x y h
    have he := finFunctionFinEquiv.injective h
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact v.code.injective (congrFun he j)⟩⟩

def vec (n : ℕ) (v : Codec K) : Codec (Fin n → K) := axis (Equiv.refl _) v

def value (c : Codec K) (x : K) : ℕ := (c.code x).val

theorem value_inj (c : Codec K) : Function.Injective c.value :=
  fun _ _ h => c.code.injective (Fin.ext h)

theorem bounded (c : Codec K) (x : K) : c.value x < 2^c.width :=
  (c.code x).isLt.trans_le (Nat.le_pow_clog (by decide) _)

theorem pair_width (u : Codec K) (v : Codec L) : (u.pair v).width ≤ u.width + v.width := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem axis_width (u : Codec K) (e : Fin n ≃ I) : (axis e u).width ≤ u.width * n := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) n

end Codec

namespace Radix
variable {α K : Type} (c : Codec K) (s : Finset α) (f : α → K)

def directory := build c.width (c.value ∘ f) s.toList

def search (v : K) := fetch (directory c s f).tree (c.value v)

theorem build_bound :
    stored (directory c s f).tree ≤ (directory c s f).visits ∧
    (directory c s f).visits ≤ (4*c.width+1)*s.card + 1 ∧
    ∀ v, path (directory c s f).tree (c.value v) ≤ c.width+1 := by
  obtain ⟨h1,h2,h3⟩ := build_counts c.width (c.value ∘ f) s.toList
  rw [Finset.length_toList] at h2
  exact ⟨h1,h2,fun _ => h3 _⟩

variable [DecidableEq K]

theorem search_items (v : K) :
    (search c s f v).items = s.toList.filter (fun a => decide (f a = v)) := by
  rw [search,directory,fetch_ok c.width (c.value ∘ f) _ _ (fun a _ => c.bounded (f a))]
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp [c.value_inj.eq_iff]

theorem search_nodup (v : K) : (search c s f v).items.Nodup := by
  rw [search_items]
  exact (Finset.nodup_toList _).filter _

theorem search_mem (v : K) (a : α) :
    a ∈ (search c s f v).items ↔ a ∈ s ∧ f a = v := by simp [search_items]

theorem search_set [DecidableEq α] (v : K) :
    (search c s f v).items.toFinset = s.filter fun i => f i = v := by
  ext i
  simp only [List.mem_toFinset,search_mem,mem_filter]

theorem search_count (v : K) :
    (search c s f v).count = (s.filter fun i => f i = v).card := by
  classical
  rw [←search_set c, List.toFinset_card_of_nodup (search_nodup c s f v)]
  rw [search,directory,fetch_ok c.width (c.value ∘ f) _ _ (fun a _ => c.bounded (f a))]

end Radix
end Word3.Probe
