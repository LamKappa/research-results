import Word3.LinkEvaluator

/-! Public RAM interface of the deployed second gate. The conclusion
uses the run, price, slot-zero and memory conditions of Job.score. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

variable {s w z v j : ℕ} {J : Job p rankOrder} {mem I : Store} {r : ℕ}
  {next : Bool} {hb : Axes.Ready b}

abbrev trace (b : Orbit.Fixed p (25*m)) (J : Job p rankOrder) (v : ℕ) :=
  history b (candidate b J.blocks) J.D (split p m J.blocks) rankOrder v

abbrev tests (b : Orbit.Fixed p (25*m)) (J : Job p rankOrder) (v : ℕ) :=
  checks b (candidate b J.blocks) J.D (split p m J.blocks) rankOrder v

def value (b : Orbit.Fixed p (25*m)) (J : Job p rankOrder) (v j : ℕ) : Bool → ℕ
  | false => (tests b J v).second.before
  | true => (tests b J v).second.value (Rank.FieldRam.atRow p J.dim (2*rankOrder) j)

theorem gate (g : Task.Engine b W next hb) (valid : J.Valid) (fits : J.Fits s w)
    (grid : Grid p m J.blocks z) (input : Axes.Input J.D z)
    (nrows : J.blocks ≤ W*Ram.bits J.n) (addresses : J.tmp ≤ (J.n+2)^W)
    (size : J.size = J.blocks * bitsPer p m J.blocks)
    (duration : (if next then v+1 else v) ≤ tailRows p m J.blocks)
    (area : J.tmp + (g.K + z^26604804) ≤ s)
    (width : (J.n+2)^Task.word g ≤ w)
    (shift : Schedule.Stored mem J.M (candidate b J.blocks))
    (state : J.State (lowRows p m J.blocks) v (trace b J v).1 mem)
    (index : mem 6=j) (menu : j < J.H) (safe : Ram.Fits w mem) :
    let e := Task.evaluation g J.n z
    ∃ out t, Run I r s w e.code mem out t ∧ t ≤ e.price j ∧
      out 0 = (value b J v j next:ℤ) ∧
      Rank.Partition.preserve mem out ∧ ∀ i, J.static i → out i = mem i := by
  have reg := fits.regions valid
  have height : J.H ≤ J.tmp := by
    have := reg.order
    have := reg.digitsAddr
    have := reg.height
    omega
  have hv : v ≤ tailRows p m J.blocks := by split at duration <;> omega
  let x : Task p m W := ⟨J,g.K,v,j,valid,size,height,menu,nrows,hv,addresses⟩
  obtain ⟨_,out,t,run,c,result,frame,_,_⟩ :=
    Task.evaluated (D:=⟨I,r,s,w⟩) (x:=x) g grid input duration rfl area fits.width width
      ⟨state,shift⟩ safe index
  have eq : x.reportValue b next=value b J v j next := by cases next <;> rfl
  rw [eq] at result
  exact ⟨_,_,run,c,result,frame⟩

end Word3.Probe.Link.Launch
