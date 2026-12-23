import Simulation
namespace UnknownLocations.Cost
open OnlineRTSP.Stack OnlineRTSP.Bit
open OnlineRTSP (Machine Poly putNat takeNat Bits)

-- No caller-owned stack contents need to survive this program. Its input is
-- just the distinct-site matrix. The solution has one natural index per
-- non-depot site, with a self-delimiting binary encoding of each index.
def Standalone (f : Solver) :=
  ∃ (m : Machine) (q : Poly), ∀ l : List Job, SiteMetric l → ∃ t,
    m.Sends (bytes (matrix l)) t ((f (matrix l)).flatMap putNat) ∧
    t ≤ q.atN (bytes (matrix l)).length

variable {f : Solver} {ρ : Rat}

theorem wrap (ok : Plain ρ f) (h : Standalone f) : StaticProgram f := by
  obtain ⟨m,q,go⟩ := h
  let a : MatIndex → Static.Table := fun i => matrix i.val
  let size := fun i => width (a i)
  let s := fun i => encode (a i)
  have data : Ready size s a := Ready.id (Bounded.base _)
  have input : Ready size s (fun i => bytes (a i)) := data.serial
  have ticks := input.unary.poly q
  let tour := fun i => f (a i)
  have raw : Ready size s (fun i => (tour i).flatMap putNat) :=
    Sim.simulate (m:=m) input ticks (fun i => go i.val i.property)
  have len : Unary size s (fun i => (tour i).length) := by
    have e : (fun i => (tour i).length) = (fun i => (a i).tail.length) := by
      funext i
      have t := (ok _ i.property).1.length_eq
      simp only [readTour,List.length_map] at t
      exact t.trans (by simp [a,matrix])
    rw [e]
    exact data.tail.unary
  have cost (x : Nat) : width x + 1 ≤ 12*(putNat x).length := by
    rw [OnlineRTSP.size_putNat]
    have := (width_nat x).2
    omega
  have more : Ready size s (fun i => (tour i).flatMap putNat ++ ([]:Bits)) :=
    raw.same (fun i => (List.append_nil _).symm)
  have decoded := Ready.scan OnlineRTSP.takeNat_put cost
    (PolyTime.id.asReady.takeNat) more len
  exact decoded.fst

theorem unwrapped (pt : StaticProgram f) : Standalone f := by
  have answer : Ready (fun i : MatIndex => width (matrix i.val))
      (fun i => encode (matrix i.val)) (fun i => (f (matrix i.val)).flatMap putNat) :=
    pt.flatMap (fun x _ => x.putNat)
  obtain ⟨code,q,run⟩ := answer
  refine ⟨emit (.seq code finalWrite),12*q+4,?_⟩
  intro l ok
  obtain ⟨k,h,b⟩ := run ⟨l,ok⟩
  have t := h [] [] [] [] []
  simp only [List.append_nil] at t
  let out := (f (matrix l)).flatMap putNat
  change Steps code (initStore (bytes (matrix l))) k (clean out) at t
  refine ⟨_,emit_sends (.seq t (output_bits out)),?_⟩
  change OnlineRTSP.Stack.weight (encode (matrix l)) + OnlineRTSP.Stack.weight (bitsTree out) + k ≤
    q.atN (bytes (matrix l)).length at b
  change k+(1+(writeCost out+unwindTime true out))+1 ≤
    12*q.atN (bytes (matrix l)).length+4
  have := tree_width out
  have := unwind_bound true out
  have := write_bound out
  omega

theorem U2 (p : 1 ≤ ρ) (ok : Plain ρ f) (h : Standalone f) :
    ∃ vm poly, ∀ A, Calendar A → Guarantee vm poly ρ f A :=
  transfer_machine p ok (wrap ok h)

theorem U1 :
    Plain (3/2) Static.solve ∧ Standalone Static.solve ∧
    ∃ vm poly, ∀ A, Calendar A →
      Guarantee vm poly (3/2) Static.solve A ∧
      2*(unknownTSP A).quiet.home ≤ 5*OPT A :=
  ⟨Static.plain,unwrapped baseline_program,deterministic_five_halves⟩

#print axioms wrap
#print axioms unwrapped
#print axioms U1
#print axioms U2
end UnknownLocations.Cost
