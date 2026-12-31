import BOne.Window

/-! From an instruction procedure on the local tape to the exact
weighted projections in the original calling convention. The translation,
header preservation and both copies are included in the time. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
namespace BOne.Window
open Word3 Word3.Ram Word3.Rank.Deploy
variable {κ p m k w U : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}

structure Body (T : Setup.Rig κ p m k) (w U : ℕ) where
  K : ℕ
  code : Code
  fee : ℕ
  degree : ℕ
  run : ∀ (r : Page T w U) (v : ℕ) (source mem : Store), K ≤ r.n →
    (r.n+2)^degree ≤ v → K+r.area ≤ v → r.Input source →
    Ram.Fits v source → Ram.Fits v mem →
    ∃ out t, Run source (r.start-9) (K+r.area) v code mem out t ∧
      t ≤ charge r.n r.time fee ∧ r.Result K out

namespace Body
variable (A : Body T w U)
def price := A.fee+32+158
def actual := Port.invoke gate A.code

private theorem extra {n z t e : ℕ} (h : t ≤ charge n z e) :
    32*t+157 ≤ charge n z (e+32+158) := by
  have a : 32*t ≤ charge n z (e+32) := by
    rw [mul_comm]
    apply (Nat.mul_le_mul h (fixed (bits_two n) 32)).trans_eq
    rw [charge,charge,pow_add,mul_assoc]
  exact charge.extra a 157

theorem serve (r : Page T w U) (D : Device) (mem : Store) (hn : A.K ≤ r.n)
    (hd : (r.n+2)^A.degree ≤ D.limit) (hs : r.start+(A.K+r.area) ≤ D.words)
    (sw : D.words ≤ D.limit) (given : r.Stored mem) (safe : Ram.Fits D.limit mem) :
    r.j.emitFixed D.input D.length D.words D.limit A.actual (charge r.n r.time A.price)
      A.K r.start r.P r.f r.g mem := by
  have hm : gate < r.start := r.control.2
  have hc : 22 ≤ gate := r.control.1
  have hv : A.K+r.area ≤ D.limit := (Nat.le_add_left ..).trans (hs.trans sw)
  have fvalid : Ram.Fits D.limit (Port.line gate mem) := by
    intro i
    have a : ∀ u ∈ Port.up gate, u.1 < D.words ∧ u.2 < D.words := by
      intro u hu
      simp only [Port.up,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
    exact (Port.copy_run (D:=D) _ safe a).safe safe (9+i)
  obtain ⟨localOut,t,run,fee,hout⟩ := A.run r D.limit _ _ hn hd hv
    ⟨mem,given,rfl⟩ fvalid (fun i => safe (r.start+i))
  obtain ⟨y,b,hr,c,view,keep,_,_⟩ := Port.execute hc hm given.place
    (D:=D) ⟨by omega,hs,sw⟩ safe run
  obtain ⟨pers,left⟩ := r.intact keep
  refine ⟨y,b,hr,c.trans (extra fee),?_,pers,left⟩
  intro i hi e
  have a := congrFun view (A.K+i.val*p^r.j.h+(Numbering.labels p r.a e).val)
  rw [Relocate.view,←Nat.add_assoc,←Nat.add_assoc] at a
  exact a.trans (hout i hi e)

end Body
end BOne.Window
