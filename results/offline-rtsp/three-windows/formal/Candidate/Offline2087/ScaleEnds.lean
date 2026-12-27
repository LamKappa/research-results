import Candidate.Offline2087.Preparation
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment Growth

theorem tiny (D M N : Nat) (p : 0<M) (u : 0<D) (b : 2*D*N < M*M)
    (c : Rat) (one : 1 ≤ D*c) : 2*sample M 0*(N:Rat)<c := by
  have h := Rat.natCast_lt_natCast.mpr b
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at h
  have m : 0 < (M:Rat) := Rat.natCast_pos.mpr p
  have z := Rat.mul_pos m m
  have e : sample M 0*((M:Rat)*M) = 1 := by
    rw [sample_mul p];change (0:Rat)*M+1=1;grind
  have eq := congrArg (fun v => 2*(D:Rat)*N*v) e
  have ge := Rat.mul_le_mul_of_nonneg_right one (Rat.le_of_lt z)
  apply (Rat.mul_lt_mul_left (Rat.natCast_pos.mpr u)).mp
  apply (Rat.mul_lt_mul_right z).mp
  grind

theorem ample (M n : Nat) (D : Rat) (m : 0<M) :
    (n:Rat)*(2*D)<sample M (M*(2*n*Request.major D+1)) := by
  have a := Rat.natCast_pos.mpr m
  have b := Rat.mul_pos a a
  have e := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (Request.major_le D))
    (Rat.natCast_nonneg (a:=n))
  apply (Rat.mul_lt_mul_right b).mp
  rw [sample_mul m]
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  have k := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt b)
  grind

namespace Request
variable {V : Type} [DecidableEq V] {q : Request V}

theorem Valid.ready (h : q.Valid) (t : Perturbation q.d q.changed q.F q.D) :
    (q.scene h).Ready :=
  ⟨h.full,h.nodup,fun e => Rat.le_of_lt (increasing t e),rfl,Nat.le_refl _⟩

theorem Valid.accurate (h : q.Valid) (t : Perturbation q.d q.changed q.F q.D)
    (j : Nat) : (q.ordinary (sample q.mesh j)).Input :=
  (h.ready t).data (Rat.le_of_lt (sample_positive q.mesh_pos j))

theorem Valid.low (h : q.Valid) (t : Perturbation q.d q.changed q.F q.D)
    (pos : 0 < q.target) : q.test 0=false := by
  let i := q.ordinary (sample q.mesh 0)
  have small : i.Small := by
    intro e
    have member : e ∈ q.edges := in_complete.mpr ⟨h.full _,h.full _⟩
    obtain ⟨z,c⟩ := integral q.edges q.X q.R_pos member
    change (q.U:Rat)*q.changed e=(z:Rat) at c
    have p := Rat.mul_pos (Rat.natCast_pos.mpr q.U_pos) (increasing t e)
    rw [c] at p
    have u := Rat.intCast_pos.mp p
    have a : 1 ≤ (q.U:Rat)*q.changed e := by
      rw [c]
      have l := Rat.intCast_le_intCast.mpr (show (1:Int) ≤ z by omega)
      rwa [Rat.intCast_one] at l
    have eq : sumOn i.vs i.p=(q.total:Rat) := (Scene.int_sum _ _).symm
    rw [eq]
    exact tiny _ _ _ q.mesh_pos q.U_pos q.low_room _ a
  have low := Instance.low_trial (h.accurate t 0) small h.zero_root
  have c : 0 < q.promised := by rw [h.promised];exact Rat.mul_pos q.gainScale_pos pos
  change decide (q.promised ≤ prize i.vs i.p i.root i.run.read.out)=false
  exact decide_eq_false (by rw [low];grind)

theorem Valid.high (h : q.Valid) (t : Perturbation q.d q.changed q.F q.D) :
    q.test q.top=true := by
  have atStart := ample q.mesh q.vs.length q.D q.mesh_pos
  have big (v) (hv : 0 < q.scaled v) :
      (q.vs.length:Rat)*(2*q.D) < sample q.mesh q.top*q.scaled v := by
    have k : 0 < q.paid v := Rat.natCast_pos.mp hv
    have m : 1 ≤ q.scaled v := by
      have u := Rat.natCast_le_natCast.mpr (show (1:Nat) ≤ q.paid v from k)
      rwa [Rat.natCast_ofNat] at u
    have e := Rat.mul_le_mul_of_nonneg_left m
      (Rat.le_of_lt (sample_positive q.mesh_pos q.top))
    rw [Rat.mul_one] at e
    change _ < sample q.mesh q.top at atStart
    grind
  exact decide_eq_true (Instance.high_trial (h.accurate t q.top) t.diameter big
    (y:=q.y) (fun v m => (h.cuts.cov v m).2))

theorem Valid.paired (h : q.Valid) (t : Perturbation q.d q.changed q.F q.D)
    (pos : 0<q.target) :
    let x := (q.ordinary q.low).run.read
    let y := (q.ordinary q.high).run.read
    ∃ lam l, Neighbor q.vs q.root q.scaled x y l q.changed lam ∧
      homeAmount q.root (history l) ≤ 2*q.D ∧
      (∀ e, Quota.load (history l) e ≤ q.changed e) ∧
      prize q.vs q.scaled q.root x.out < q.promised ∧ q.promised ≤ prize q.vs q.scaled q.root y.out := by
  obtain ⟨a₀,a₁,s,k,u,v,w⟩ :=
    bracket q.small_spacing q.span_le q.test (h.low t pos) (h.high t)
  obtain ⟨lam,l,z,c,p⟩ := adjacent_runs (b:=q.scene h) (α:=q.low) (γ:=q.high)
    (h.ready t) (increasing t) t.diameter s k u v w
  have lower : ¬q.promised ≤ prize q.vs q.scaled q.root (q.ordinary q.low).run.read.out :=
    of_decide_eq_false a₀
  refine ⟨lam,l,z,c,p,?_,of_decide_eq_true a₁⟩
  change prize q.vs q.scaled q.root (q.ordinary q.low).run.read.out < q.promised
  grind

end Request
end Offline2087.Quota
