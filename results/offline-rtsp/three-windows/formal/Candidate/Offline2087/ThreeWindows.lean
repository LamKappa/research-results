import Candidate.Offline2087.PrintOrder

/-! Final statement for the closed, single-vehicle, offline problem.
Only the encoded instance is available to the program. The universal
comparison is quantified after the output and contains the entire service time. -/
namespace Offline2087
open OnlineRTSP

def threeWindows : Algorithm := selectPlan (Root.menu 999999)

theorem certified_grid {m : Nat} (h : m+1=1000000) : Certifies (selectPlan (Root.menu m)) :=
  root_to_machine (Root.menu_code m) (Root.represents_all h)

theorem threeWindows_spec : Certifies threeWindows :=
  certified_grid (m:=999999) rfl

theorem full : FullClaim := ⟨threeWindows,threeWindows_spec⟩

/-- The same output in the physical model, without the grouping interface.
There is no assumption about the number of distinct dates or bit lengths. -/
theorem offline_closed :
    ∃ (machine : Machine) (poly : Poly), ∀ (n : Nat) (d : Data n) (r : Calendar n)
      (nonneg : ∀ i, 0≤r i),
      let instanceAt : Case := ⟨n,⟨d,r,nonneg⟩⟩
      let xs := threeWindows instanceAt
      ∃ ticks : Nat,
        machine.Sends (encodeInput d r) ticks (Bit.writePlan (schedule d r none 0 xs)) ∧
        ticks ≤ poly.atN (encodeInput d r).length ∧
        Full xs ∧
        Feasible d r (direct d r none 0 xs) ∧
        jobs (direct d r none 0 xs)=xs ∧
        arrive d (start n) (direct d r none 0 xs)=⟨none,finish d r none 0 xs⟩ ∧
        Trace d r none 0 xs (readTape (Bit.writePlan (schedule d r none 0 xs)))
          (direct d r none 0 xs) (finish d r none 0 xs) ∧
        (∃ w, Feasible d r w ∧ elapsed d w=OPT d r) ∧
        finish d r none 0 xs≤(16695661739/8000000000:Rat)*OPT d r ∧
        (∀ w, Feasible d r w → 8000000000*finish d r none 0 xs≤16695661739*elapsed d w) ∧
        (OPT d r=0 → finish d r none 0 xs=0) := by
  obtain ⟨m,p,v⟩ := threeWindows_spec
  refine ⟨m,p,?_⟩
  intro n d r pos i xs
  obtain ⟨t,moved,b,time,valid,price,all⟩ := v i
  obtain ⟨feasible,ordered,ends⟩ := valid
  have full : Full xs := by
    change Full (result threeWindows i).order
    rw [←ordered]
    exact feasible.2.2
  have opt := (true_optimum d r (OPT d r)).mp rfl
  refine ⟨t,moved,b,full,feasible,ordered,ends,time,opt.1,price,all,?_⟩
  intro eq
  have p₀ : finish d r none 0 xs ≤ factor*OPT d r := price
  rw [eq,Rat.mul_zero] at p₀
  have f := finish_future d r none 0 xs
  rw [d.diag,Rat.zero_add] at f
  exact Rat.le_antisymm p₀ f
end Offline2087
