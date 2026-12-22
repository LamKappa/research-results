import RP.SF167.RouteBase
namespace R67.Net.Band
noncomputable section
open Finset
open scoped Classical
open ForestDP
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {m₀ u₀ : V → V → ℚ}


def memo {I R : Type} [DecidableEq I] (ids : List I) (fallback : R)
    (f : I → R) : I → R :=
  let table := ids.map fun i => (i,f i)
  fun i => lookup i fallback table

theorem memo_at {I R : Type} [DecidableEq I] {i : I} {ids : List I}
    (fallback : R) (f : I → R) (hi : i ∈ ids) :
    memo ids fallback f i = f i := lookup_tab _ _ _ hi

def square {R : Type} (vs : List V) (fallback : R) (f : V → V → R) : V → V → R :=
  let table := memo (vs.product vs) fallback (fun i => f i.1 i.2)
  fun x y => table (x,y)

omit [Fintype V] in
theorem square_eq {R : Type} {vs : List V} (hvs : ∀ v, v ∈ vs) (fallback : R)
    (f : V → V → R) : square vs fallback f = f := by
  funext x y
  exact memo_at _ (fun i : V × V => f i.1 i.2) (List.mem_product.mpr ⟨hvs _,hvs _⟩)

@[noinline] def buffer {R : Type} (vs : List V) (f : V → V → R) :=
  (vs.product vs).map fun i => (i,f i.1 i.2)

def fetch {R : Type} (fallback : R) (data : List ((V × V) × R)) (x y : V) :=
  lookup (x,y) fallback data

omit [Fintype V] in
theorem fetch_buffer {R : Type} {vs : List V} (hvs : ∀ v, v ∈ vs)
    (fallback : R) (f : V → V → R) :
    fetch fallback (buffer vs f) = f :=
  square_eq hvs fallback f

structure Note (V R : Type) where
  trace : List (V × V)
  fee : R

namespace Note
variable {R : Type} [AddCommMonoid R] [LinearOrder R] (q₀ : V → V → R)

def seed (x y : V) : Note V R :=
  if x=y then ⟨[],0⟩ else ⟨[(x,y)],q₀ x y⟩

def front (x y : V) (r : Note V R) : Note V R :=
  ⟨(x,y)::r.trace,q₀ x y+r.fee⟩

def relaxStep (vs : List V) (can : V → V → Bool) (old : V → V → Note V R) (x y : V) :=
  let next := ((vs.filter (can x)).map fun v => front q₀ x v (old v y))
  argmin Note.fee next (seed q₀ x y)

@[noinline] def prepared (vs : List V) (can : V → V → Bool) :
    ℕ → List ((V × V) × Note V R)
  | 0 => (vs.product vs).map fun i => (i,seed q₀ i.1 i.2)
  | n+1 =>
    let data := prepared vs can n
    let old := fun x y => lookup (x,y) (⟨[],0⟩ : Note V R) data
    (vs.product vs).map fun i => (i,relaxStep q₀ vs can old i.1 i.2)

def stored (vs : List V) (can : V → V → Bool) (n : ℕ) :=
  let data := prepared q₀ vs can n
  fun x y => lookup (x,y) (⟨[],0⟩ : Note V R) data

omit [Fintype V] in
theorem stored_zero {vs : List V} (hvs : ∀ v, v ∈ vs) (can : V → V → Bool) :
    stored q₀ vs can 0 = seed q₀ := by
  funext x y
  exact lookup_tab _ (fun i : V × V => seed q₀ i.1 i.2) _
    (List.mem_product.mpr ⟨hvs x,hvs y⟩)

omit [Fintype V] in
theorem stored_succ {vs : List V} (hvs : ∀ v, v ∈ vs) (can : V → V → Bool) (n : ℕ) :
    stored q₀ vs can (n+1) = relaxStep q₀ vs can (stored q₀ vs can n) := by
  funext x y
  exact lookup_tab _ (fun i : V × V =>
    relaxStep q₀ vs can (stored q₀ vs can n) i.1 i.2) _
    (List.mem_product.mpr ⟨hvs x,hvs y⟩)

end Note

def can (g : Net V E D) (N : Finset E) (x y : V) :=
  seen g.ends (@Finset.serial V g.data.codeV univ) (@Finset.serial E g.data.codeE N) x y

theorem can_test (g : Net V E D) (N : Finset E) (x y : V) :
    can g N x y = true ↔ g.walk N x y := by
  simpa only [can,serial_toFinset] using
    reachable (g:=g) (vs:=(@Finset.serial V g.data.codeV univ)) (by simp) (@Finset.serial E g.data.codeE N) x y

def shortestAt (g : Net V E D) (N : Finset E) (q₀ : V → V → ℚ) (n : ℕ) :=
  Note.stored q₀ (@Finset.serial V g.data.codeV univ) (can g N) n

omit [DecidableEq E] in
theorem baseStep (g : Net V E D) (N : Finset E) (q₀ : V → V → ℚ) :
    shortestAt g N q₀ 0 = Note.seed q₀ :=
  Note.stored_zero _ (vs:=(@Finset.serial V g.data.codeV univ)) (by simp) _

omit [DecidableEq E] in
theorem mainStep (g : Net V E D) (N : Finset E) (q₀ : V → V → ℚ) (n : ℕ) :
    shortestAt g N q₀ (n+1) =
      Note.relaxStep q₀ (@Finset.serial V g.data.codeV univ) (can g N) (shortestAt g N q₀ n) := by
  exact Note.stored_succ _ (vs:=(@Finset.serial V g.data.codeV univ)) (by simp) _ _
end Desk
end
end R67.Net.Band
