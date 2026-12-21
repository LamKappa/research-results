import Word3.LinkHostCall
import Word3.LinkSource

/-! Wrapper for one actual ordinal. The caller prefix supplies the
level and ordinal in registers 15 and 16. The translated kernel only
reads protected cells between 9 and the private region. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}

namespace Host
open Ram.Relocate

variable {P : X → Panel α b} {x : X} {B s z i j : ℕ}
    {D : Device} {m n : Store} {body : Ram.Code}

def localDev (D : Device) (B s : ℕ) (m : Store) : Device :=
  ⟨line m,B-9,s,D.limit⟩

def quiet (B s : ℕ) (m n : Store) :=
  ∀ j ≥ 9, (j ≤ 14 ∨ 22 ≤ j) → j < B ∨ B+s ≤ j → n j=m j

theorem quiet.refl (B s : ℕ) (m : Store) : quiet B s m m := fun _ _ _ _ => rfl

theorem quiet.trans {u : Store} (h : quiet B s m n) (k : quiet B s n u) : quiet B s m u :=
  fun _ hi h1 h2 => (k _ hi h1 h2).trans (h _ hi h1 h2)

def outer (B s : ℕ) (m n : Store) :=
  n 0=m 0 ∧ ∀ j ≥ 9, j < B ∨ B+s ≤ j → n j=m j

theorem outer.quiet (h : outer B s m n) : Host.quiet B s m n :=
  fun _ hj _ hx => h.2 _ hj hx

theorem outer.low (h : outer B s m n) (lo : 22 ≤ B) (j : ℕ) (hj : 9 ≤ j) (ht : j<22) :
    n j=m j := h.2 _ hj (.inl (by omega))

def Safe (D : Device) (B : ℕ) (m : Store) := Ram.Fits D.limit (view B m)

theorem simulate (r : Area D B s) (base : m 0 = B) (fit : Safe D B m)
    {Q : Store → Prop} {t : ℕ}
    (h : Achieves (localDev D B s m) body (view B m) t Q) :
    Achieves D (translate body) m (32*t) fun n =>
      outer B s m n ∧ Safe D B n ∧ Q (view B n) := by
  obtain ⟨u,c,run,lt,post⟩ := h
  obtain ⟨y,t',hr,ht,g,px⟩ := sim (x:=m) r run ⟨base,rfl⟩ fit (saved.refl _ _)
  refine ⟨y,t',hr,ht.trans (Nat.mul_le_mul_left _ lt),⟨g.base.trans base.symm,?_⟩,?_,?_⟩
  · rintro i hi (h1|h1)
    · exact px _ hi h1
    · have he := (reads g (i-B)).trans (run.outside (i:=i-B) (by change s ≤ _;omega))
      simpa [view,show B+(i-B)=i by omega] using he
  · unfold Safe
    rw [g.cells]
    exact run.safe fit
  · rw [g.cells];exact post

def point (B s : ℕ) (D : Device) (C : Context X) (x : X) (m : Store) :=
  C.ready x (localDev D B s m) (view B m)

structure Runway (P : X → Panel α b) (C : Context X) (x : X)
    (B s : ℕ) (D : Device) (z : ℕ) : Prop where
  area : Area D B s
  low : 38 ≤ B
  fence : 45 ≤ C.fence x
  cap : z ≤ C.fence x
  top : C.fence x ≤ s
  word : (C.n x+2)^z ≤ D.limit
  stable : ∀ m n, point B s D C x m → quiet B s m n → point B s D C x n

omit [Fact p.Prime] in
theorem Runway.enough (r : Runway P C x B s D z) (m : Store) :
    Enough C z x (localDev D B s m) :=
  ⟨r.cap,r.top,by have := r.area.space;have := r.area.short;change s ≤ D.limit;omega,r.word⟩

def callTrial (K : ℕ) (body : Ram.Code) :=
  translate (.seq (.atom (.const 24 K)) body)

end Host
end Word3.Probe.Link
