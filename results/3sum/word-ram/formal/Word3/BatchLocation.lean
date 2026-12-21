import Word3.BatchOrder
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
namespace Task
variable (x : Task T w)
theorem location_bound {z : ℤ} (hz : z ∈ x.data.target) (g : x.A) (f : x.U) :
    x.location z g f < x.cells := by
  unfold location cells
  exact Kron.block_lt (x.boundC z hz) (Numbering.labels p x.h ((highMap p m x.l).symm (g,f))).isLt


private theorem split {A B R : Type} {n : ℕ} (d : (A × B) ≃ R) (e : R ≃ Fin n)
    {i j : ℕ} {g h : A} {f l : B}
    (t : i*n + (e (d (g,f))).val = j*n + (e (d (h,l))).val) :
    i = j ∧ g=h ∧ f=l := by
  obtain ⟨a,b⟩ := Kron.block_inj (e (d (g,f))).isLt (e (d (h,l))).isLt t
  exact ⟨a,Prod.mk.inj (d.injective (e.injective (Fin.ext b)))⟩

theorem location_inj {z t : ℤ} (hz : z ∈ x.data.target) (ht : t ∈ x.data.target)
    {g r : x.A} {f u : x.U} (h : x.location z g f = x.location t r u) :
    z = t ∧ g = r ∧ f = u := by
  unfold location at h
  have e := split (highMap p m x.l).toEquiv.symm (Numbering.labels p x.h)
    (i:=x.position z) (j:=x.position t) (g:=g) (h:=r) (f:=f) (l:=u) h
  exact ⟨x.inject z hz t ht e.1,e.2⟩

end Task
end Word3.DenseJob
