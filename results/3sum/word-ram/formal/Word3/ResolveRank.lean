import Word3.ResolveView

/-! Read the delivered packed high, middle, tail and collision arrays
    at the original occurrence offsets used by Setup.job. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1900
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
namespace Word3.Resolve
open Ram Probe.Axes
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}


private theorem same_codes {d d' h h' l l' t t' : ℕ}
    {P : Rank.Plan p d h (l+t)} {Q : Rank.Plan p d' h' (l'+t')}
    {u : Rank.Dig p d} {v : Rank.Dig p d'}
    (hd : d=d') (hh : h=h') (hl : l=l') (ht : t=t')
    (he : HEq P Q) (hv : HEq u v) :
    Rank.Packed.pack (P.high u) = Rank.Packed.pack (Q.high v) ∧
    Rank.Packed.pack (Rank.middleMap l t P u) = Rank.Packed.pack (Rank.middleMap l' t' Q v) ∧
    Rank.Packed.pack (Rank.tailMap l t P u) = Rank.Packed.pack (Rank.tailMap l' t' Q v) := by
  subst d' h' l' t'
  rw [eq_of_heq he,eq_of_heq hv]
  exact ⟨rfl,rfl,rfl⟩

namespace View
variable (v : View T w)

abbrev N := Rank.Raw.total v.inst
def start := Setup.ranks v.u + Rank.Deploy.output rankOrder v.n
def vec := Rank.Raw.allVectors p v.b v.off v.inst v.q

theorem upper : v.start + 4*v.N = Setup.coeff v.u := by
  rw [start,Setup.coeff,Rank.Deploy.matrix,←Nat.add_assoc]

theorem vD : v.J.dim = v.d+1 := by simp only [Rank.Deploy.Job.dim,J,Setup.job,d,n]
theorem vVec (i : Fin v.N) : HEq (v.J.all i) (v.vec i) := by
  simp only [Rank.Deploy.Job.all,vec,J,Setup.job,n,b,off,inst]
  exact HEq.rfl
theorem vP (P : Rank.Plan p (v.d+1) v.h v.low) : HEq (v.castPlan P) P := by
  simp only [castPlan,J,Setup.job,Rank.Deploy.Job.dim,d,n]
  exact HEq.rfl

theorem base_codes {r : Store} (P : Rank.Plan p (v.d+1) v.h v.low)
    (hr : v.J.Labels v.J.l v.J.t (v.castPlan P) (Relocate.view (Setup.ranks v.u) r)) (i : Fin v.N) :
    r (v.start+i.val) = ↑(Rank.Packed.pack (P.high (v.vec i))) ∧
    r (v.start+v.N+i.val) = ↑(Rank.Packed.pack (Rank.middleMap v.l v.t P (v.vec i))) ∧
    r (v.start+2*v.N+i.val) = ↑(Rank.Packed.pack (Rank.tailMap v.l v.t P (v.vec i))) := by
  have h := same_codes (p:=p) (d:=v.J.dim) (h:=v.J.h) (l:=v.J.l) (t:=v.J.t) (d':=v.d+1) (h':=v.h) (l':=v.l) (t':=v.t) (P:=v.castPlan P) (Q:=P) (u:=v.J.all i) (v:=v.vec i)
    v.vD (show v.J.h = v.h by rfl) (show v.J.l=v.l by rfl) (show v.J.t=v.t by rfl) (v.vP P) (v.vVec i)
  have he := hr
  unfold start
  exact ⟨(by rw [Nat.add_assoc]; exact (he.high i).trans (congrArg Nat.cast h.1)),
    (by rw [Nat.add_assoc (Setup.ranks _),Nat.add_assoc (Setup.ranks _)]; exact (he.middle i).trans (congrArg Nat.cast h.2.1)),
    (by rw [Nat.add_assoc (Setup.ranks _),Nat.add_assoc (Setup.ranks _)]; exact (he.tail i).trans (congrArg Nat.cast h.2.2))⟩

theorem codes {r : Store} (hr : v.available r) (i : Fin v.N) :
    r (v.start+i.val) = ↑(Rank.Packed.pack (v.plan.high (v.vec i))) ∧
    r (v.start+v.N+i.val) = ↑(Rank.Packed.pack (Rank.middleMap v.l v.t v.plan (v.vec i))) ∧
    r (v.start+2*v.N+i.val) = ↑(Rank.Packed.pack (Rank.tailMap v.l v.t v.plan (v.vec i))) :=
  v.base_codes v.plan hr.1 i

end View
end Word3.Resolve
