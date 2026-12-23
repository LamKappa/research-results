import Bridge
import StaticCore.StaticBits

namespace UnknownLocations.Cost
open OnlineRTSP OnlineRTSP.Stack OnlineRTSP.Bit OnlineRTSP.Network

variable {I : Type} {n : I → Nat} {s : I → Expr} {r : I → List Job}
-- A finite-control bit machine gets a packed input tree and returns a
-- packed output tree. Unlike PT.compiled this does not first parse a bit list.
theorem output {X : Type} [Codec X] {y : I → X} (h : Ready n s y) :
    ∃ (vm : Machine) (p : Poly), ∀ i, ∃ t,
      vm.Sends (pack (s i)) t (pack (encode (y i))) ∧ t ≤ p.atN (n i) := by
  obtain ⟨code,p,time⟩ := h.serial
  refine ⟨emit (.seq code finalWrite), 12*p+4, fun i => ?_⟩
  obtain ⟨k,tr,b⟩ := time i
  have t := tr [] [] [] [] []
  simp only [List.append_nil] at t
  let l := pack (encode (y i))
  change Steps code (initStore (pack (s i))) k (clean l) at t
  refine ⟨_,emit_sends (.seq t (output_bits l)),?_⟩
  have hb : Stack.weight (s i)+Stack.weight (bitsTree l)+k ≤ p.atN (n i) := b
  change k+(1+(writeCost l+unwindTime true l))+1 ≤ 12*p.atN (n i)+4
  have := tree_width l
  have := unwind_bound true l
  have := write_bound l
  omega

def form (r : List Job) (m : SiteMetric r) :=
  Static.asSpace _ (Static.valid m)

theorem matrix_time (tab : Ready n s (fun i => matrix (r i))) (ok : ∀ i, SiteMetric (r i)) :
    Ready n s (fun i => Static.solve (matrix (r i))) := by
  let m := fun i => (r i).length+1
  let d := fun i => form (r i) (ok i)
  let pool := fun i => List.finRange (m i)
  have len : Unary n s m := by
    have e : (fun i => (matrix (r i)).length) = m := by funext i; simp [matrix,m]
    exact e ▸ tab.unary
  have u : Pool n s pool := by
    refine ⟨?_, fun _ _ => List.mem_finRange _⟩
    apply Display.calc
    exact (len.indices.transform (fun _ a => encode a) (fun t _ => t)).values
  have start : Calc n s (fun i => (0 : Fin (m i))) := tab.const (0:Nat)
  have metric : Apply n s (fun i => fare (d i)) := by
    intro J z p a ctx e
    have row : Ready (fun j => n (p j)) z (fun j => (a j).1.val) := e.fst
    have col : Ready (fun j => n (p j)) z (fun j => (a j).2.val) := e.snd
    have table := tab.pull p ctx
    have read := (table.index row).fromOpt (table.nil Rat)
    exact (read.index col).fromOpt (row.const (0:Rat))
  have travel := u.travel u.data start metric
  have indices := travel.asDisplay.transform (fun _ x => x.val) (fun i _ => i)
  apply indices.values.same
  intro i
  have sz : (matrix (r i)).length-1 = (r i).length := by simp [matrix]
  unfold Static.solve
  rw [sz,Static.route]
  simp only [Static.valid (ok i),↓reduceDIte]
  rw [Stored.travel_eq _ (u.full i)]
  rfl

theorem static_machine :
    ∃ (vm : Machine) (p : Poly), ∀ l : List Job, SiteMetric l → ∃ t,
      vm.Sends (pack (encode (matrix l))) t (pack (encode (Static.solve (matrix l)))) ∧
      t ≤ p.atN (Bit.width (matrix l)) := by
  let tab := fun i : {l // SiteMetric l} => matrix i.val
  have h : Ready (fun i => Bit.width (tab i)) (fun i => encode (tab i)) tab :=
    Ready.id (Bounded.base _)
  obtain ⟨vm,p,go⟩ := output (matrix_time (I:={l : List Job // SiteMetric l}) (r:=fun i => i.val) h (fun i => i.property))
  exact ⟨vm,p,fun l g => go ⟨l,g⟩⟩

#print axioms matrix_time
#print axioms static_machine
end UnknownLocations.Cost
