import Priority
namespace UnknownLocations.Observed
open OnlineRTSP.Stack OnlineRTSP.Bit Cost
open OnlineRTSP (Machine Poly Bits putNat)

/-- Audit interface of a streaming strategy. The recorder receives the
last frame only. It does not announce end-of-input to the online machine.
The strategy is allowed arbitrary work tapes in a frame. -/
def Feed (z : List Job → Log) :=
  ∃ (state : List Job → Bits) (stepper reader : Machine) (p q : Poly),
   (∀ a x, Calendar (a++[x]) → ∃ t,
     stepper.Sends (true::(state a ++ bytes x)) t (state (a++[x])) ∧
     t ≤ p.atN (width (a++[x]))) ∧
   (∀ a, Calendar a → ∃ t,
     reader.Sends (state a) t ((ids z a).flatMap putNat) ∧ t ≤ q.atN (width a))

theorem run_frames {v : List Job → Bits} {z : Machine} {p : Poly}
    (stepper : ∀ a x, Calendar (a++[x]) → ∃ t,
     z.Sends (true::(v a ++ bytes x)) t (v (a++[x])) ∧
     t ≤ p.atN (width (a++[x]))) :
    Ready (fun i : Index => width i.val) (fun i => encode i.val) (fun i => v i.val) := by
  let u : Index → List Job := Subtype.val
  let n := fun i => width (u i)
  let s := fun i => encode (u i)
  have input : Ready n s u := Ready.id (Bounded.base _)
  have size (a) (cal : Calendar a) : (v a).length ≤ (v []).length + p.atN (width a) := by
    induction a using byEnd with
    | nil => omega
    | push a x _ =>
      obtain ⟨t,go,bd⟩ := stepper a x cal
      have := go.writes
      omega
  have cap : Bounded (fun j : OnlineRTSP.Bit.Visit u => n j.i)
      (fun j => width (v j.prev)) := by
    refine ⟨4*(Poly.const (v []).length + p)+1,?_⟩
    intro j
    have m : Calendar (j.prev++j.a::j.rest) := j.eq ▸ (show Calendar (u j.i) from j.i.property)
    have h := size j.prev (calendar_prefix m)
    have sub : j.prev.Sublist (u j.i) := by rw [j.eq];exact List.sublist_append_left ..
    have le : p.atN (width j.prev) ≤ p.atN (n j.i) := p.mono (sub_width sub)
    have w := (width_bits_nat (v j.prev)).2
    change width (v j.prev) ≤ 4*((v []).length + p.atN (n j.i))+1
    omega
  apply Calc.use
  apply input.calc.scan (fun _ => v) (input.const (v [])).calc cap
  intro ctx x q sub
  have raw : Ready _ ctx (fun j => true :: (v j.prev ++ bytes j.a)) :=
    (sub.const true).cons (q.use.append x.use.serial)
  have clock := ((input.serial.unary.poly p).reindex OnlineRTSP.Bit.Visit.i).after sub
  apply Ready.calc
  apply Sim.simulate (m:=z) raw clock
  intro j
  have e : u j.i = (j.prev ++ [j.a]) ++ j.rest := by simp [j.eq]
  have m : Calendar ((j.prev ++ [j.a]) ++ j.rest) := e ▸ (show Calendar (u j.i) from j.i.property)
  obtain ⟨t,go,bd⟩ := stepper j.prev j.a (calendar_prefix m)
  have w : width (j.prev++[j.a]) ≤ width (u j.i) := by
    rw [e];exact sub_width (List.sublist_append_left ..)
  exact ⟨t,go,Nat.le_trans bd (p.mono w)⟩

theorem feed_replay {z : List Job → Log} (feed : Feed z) : Replay z := by
  obtain ⟨_,vm,reader,p,q,go,read⟩ := feed
  let u : Index → List Job := Subtype.val
  let n := fun i => width (u i)
  let s := fun i => encode (u i)
  have inp : Ready n s u := Ready.id (Bounded.base _)
  have output : Ready n s (fun i => (ids z (u i)).flatMap putNat) :=
    Sim.simulate (m:=reader) (run_frames go) (inp.serial.unary.poly q)
      (fun i => read _ i.property)
  obtain ⟨code,q',exec⟩ := output
  refine ⟨emit (.seq code finalWrite),12*q'+4,?_⟩
  intro l ok
  obtain ⟨k,h,b⟩ := exec ⟨l,ok⟩
  have t := h [] [] [] [] []
  simp only [List.append_nil] at t
  let out := (ids z l).flatMap putNat
  change Steps code (initStore (bytes l)) k (clean out) at t
  refine ⟨_,emit_sends (.seq t (output_bits out)),?_⟩
  change OnlineRTSP.Stack.weight (encode l) + OnlineRTSP.Stack.weight (bitsTree out) + k ≤
    q'.atN (bytes l).length at b
  change k+(1+(writeCost out+unwindTime true out))+1 ≤ 12*q'.atN (bytes l).length+4
  have := tree_width out
  have := unwind_bound true out
  have := write_bound out
  omega

theorem batch_feed {ρ : Rat} {f : Solver} (p : 1 ≤ ρ) (ok : Plain ρ f) (pt : Standalone f) :
    Feed (batches ρ f).log := by
  have alt := wrap ok pt
  obtain ⟨vm,b,go⟩ := wired_step p ok alt
  let frm (i : Index) := Cost.retained ρ f i.val
  let n := fun i : Index => width i.val
  obtain ⟨q,c⟩ := old_bound p ok alt
  have data : Ready n (fun i => encode (frm i)) frm :=
    Ready.id ⟨q,fun i => c _ i.property⟩
  have a : Ready n (fun i => encode (frm i)) (fun i => i.val) :=
    data.fst.same (fun _ => saved_history _)
  have table := logTime (run_time p ok (generic alt) a (fun i => i.property))
  have answer : Ready n (fun i => encode (frm i)) (fun i =>
      (ids (batches ρ f).log i.val).flatMap putNat) :=
    (table.mapWith (fun _ => Job.id) (fun x _ => (job x).fst)).flatMap (fun x _ => x.putNat)
  obtain ⟨code,q',exec⟩ := answer
  refine ⟨fun a => bytes (Cost.retained ρ f a),vm,emit (.seq code finalWrite),b,12*q'+4,?_,?_⟩
  · intro a x m
    obtain ⟨k,w,bd⟩ := go _ _ m
    simp only [saved_packet]
    exact ⟨k,w,Nat.le_trans (by unfold wireCharge;omega) bd⟩
  · intro l m
    obtain ⟨k,h,u⟩ := exec ⟨l,m⟩
    have t := h [] [] [] [] []
    simp only [List.append_nil] at t
    let out := (ids (batches ρ f).log l).flatMap putNat
    change Steps code (initStore (bytes (Cost.retained ρ f l))) k (clean out) at t
    refine ⟨_,emit_sends (.seq t (output_bits out)),?_⟩
    change OnlineRTSP.Stack.weight (encode (Cost.retained ρ f l)) +
      OnlineRTSP.Stack.weight (bitsTree out)+k ≤ q'.atN (width l) at u
    change k+(1+(writeCost out+unwindTime true out))+1 ≤ 12*q'.atN (width l)+4
    have := tree_width out
    have := unwind_bound true out
    have := write_bound out
    omega
#print axioms feed_replay
#print axioms batch_feed
end UnknownLocations.Observed
