import Word3.BatchHeader

/-! Connect the ordinary key calculation to the physical loader, so
neither addresses nor prefilled data slabs are required from a caller. -/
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
variable {Q : X → Task T w} {u : (x : X) → (Q x).Chunk}
variable {B : X → ℕ} {U : Panel.Engine T} {x : X} {D : Device} {s y z : Store}

def Placed (C : Context X) (Q : X → Task T w) (U : Panel.Engine T) (B : X → ℕ)
    (u : (x : X) → (Q x).Chunk) : Goal X :=
  fun x D m y => C.ready x D y ∧ Outside C B (fun z => B z+(Q z).space U) x m y ∧
    U.Prepared (Q x).v (Q x).e (B x) y ((Q x).column (u x)) ((Q x).records (u x))

namespace Bay
variable (b : Bay C Q U B)
include b

theorem prepare (g : Group C Q u) (lo : ∀ x, 9 ≤ B x) :
    Does C (fun x => 2*(Q x).count) (Placed C Q U B u) := by
  apply Does.seq (b.record g) (b.jump lo) (fun _ => rfl) (fun _ => rfl) (fun _ t => t.1)
  rintro x D m s y _ ⟨r,frame,tape⟩ p
  obtain ⟨l,h,w⟩ := b.space r
  have d := cap_start Q x U
  have change (j : ℕ) (hj : (Q x).cap U ≤ j) :
      Relocate.view (B x) y j = Relocate.view (B x) s j :=
    outside (j:=B x+j) p (show 9 ≤ B x+j by omega) (.inr (by omega)) (.inr (by omega))
  refine ⟨p.ready,?_,?_⟩
  · intro i hi e t
    apply (outside p hi e ?_).trans (frame i hi e t)
    dsimp only [Task.space] at t
    omega
  · refine ⟨p.cells (Stamp.reg 0 B) (by simp [header]),
      p.cells (Stamp.atNat B (fun x => (Q x).v)) (by simp [header]),
      p.cells (Stamp.atNat (fun x => B x+1) (fun x => (Q x).e)) (by simp [header]),
      p.cells (Stamp.atNat (fun x => B x+2) (fun x => (Q x).cap U)) (by simp [header]),
      p.cells (Stamp.atNat (fun x => B x+3) (fun x => (Q x).count)) (by simp [header]),?_⟩
    intro i hi
    have a := tape i hi
    exact ⟨(change _ (Nat.le_add_right ..)).trans a.1,
      (change _ ((Nat.le_add_right ..).trans (Nat.le_succ _))).trans a.2⟩

theorem load (g : Group C Q u) (lo : ∀ x, 9 ≤ B x) :
    Does C (fun x => 2*(Q x).count+(Q x).ticks U)
      (fun x D m y => C.ready x D y ∧
        Outside C B (fun z => B z+(Q z).space U) x m y ∧
        (Q x).Slab U (u x) (B x) y) := by
  obtain ⟨c,a,d,t,r⟩ := b.prepare g lo
  refine ⟨.seq c U.code,a,d+U.degree w,t+0+1+1+1,?_⟩
  intro x D m init
  obtain ⟨s,i,rs,ti,ready,frame,prep⟩ := r (init.weaken le_rfl (Nat.le_add_right ..))
  have room : Relocate.Area D (B x) ((Q x).space U) :=
    ⟨lo x,(b.fits ready).2.2,init.short⟩
  have large : ((Q x).n+2)^U.degree w ≤ D.limit := by
    rw [b.size]
    exact init.width (by omega)
  obtain ⟨y,j,ry,tj,_,_,slab,keep⟩ :=
    (Q x).run U (u x) prep room large (rs.safe init.valid)
  have eq (l) (hl : 9 ≤ l) (q : l < B x ∨ B x+(Q x).space U ≤ l) : y l=s l :=
    keep l hl (q.imp_right fun h => (Nat.add_le_add_left (Nat.le_add_right ..) _).trans h)
  refine ⟨y,_,.seq rs ry,?_,b.intact ready eq,fun l hl e q =>
    (eq l hl q).trans (frame l hl e q),slab⟩
  have ii : i ≤ charge (C.n x) (2*(Q x).count+(Q x).ticks U) t :=
    ti.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_add_right ..)))
  have jj : j ≤ charge (C.n x) (2*(Q x).count+(Q x).ticks U) 0 := by
    rw [charge,pow_zero,Nat.mul_one];omega
  exact charge.extra (charge.plus ii jj) 1

end Bay
end Word3.DenseJob
