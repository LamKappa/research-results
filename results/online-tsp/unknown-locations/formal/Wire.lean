import General
namespace UnknownLocations.Cost
open OnlineRTSP.Stack OnlineRTSP.Bit
open OnlineRTSP (Machine Poly)

abbrev Frame := List Job × Bool × Panel
def vacant : Frame := ([],false,(⟨0,[]⟩,[],0))
def retained (ρ : Rat) (f : Solver) (A : List Job) : Frame :=
  match A.reverse with
  | [] => vacant
  | x :: l => packet ρ f l.reverse x

variable {ρ : Rat} {f : Solver} {A B : List Job} {x : Job}
theorem saved_packet (a : List Job) (x : Job) :
    retained ρ f (a++[x]) = packet ρ f a x := by
  simp [retained]

theorem saved_history (a : List Job) : (retained ρ f a).1 = a := by
  induction a using byEnd with
  | nil => rfl
  | push a x _ => rw [saved_packet]; rfl

-- No free parsing or projection by the external device. It appends one
-- incoming row to a retained bit string, with a single binary node marker.
def signal (a : Frame) (x : Job) := true :: (bytes a ++ bytes x)

theorem signal_exact (a : Frame) (x : Job) : signal a x = bytes (a,x) := rfl

theorem old_bound (p : 1 ≤ ρ) (ok : Plain ρ f) (pt : StaticProgram f) :
    ∃ q : Poly, ∀ a, Calendar a → width (retained ρ f a) ≤ q.atN (width a) := by
  obtain ⟨vm,q,stepper⟩ := packet_machine p ok pt
  refine ⟨q + .const (width vacant),?_⟩
  intro a m
  induction a using byEnd with
  | nil => exact Nat.le_add_left _ _
  | push a x _ =>
    obtain ⟨k,h,b⟩ := stepper a x m
    have w : width (packet ρ f a x) ≤ k := h.writes
    rw [saved_packet]
    rw [frame_size] at b
    exact Nat.le_trans (Nat.le_trans w b) (Nat.le_add_right _ _)

abbrev Hist (ρ : Rat) (f : Solver) (j : Input) :=
  (retained ρ f j.val.1,j.val.2)

def wireCharge (input steps out : Nat) := 1+4*input+steps+4*out

theorem wired_step (p : 1 ≤ ρ) (ok : Plain ρ f) (pt : StaticProgram f) :
    ∃ (vm : Machine) (q : Poly), ∀ a x, Calendar (a++[x]) →
    ∃ k, vm.Sends (signal (retained ρ f a) x) k (bytes (packet ρ f a x)) ∧
      wireCharge (signal (retained ρ f a) x).length k (bytes (packet ρ f a x)).length ≤
        q.atN (width (a++[x])) := by
  obtain ⟨bound,u⟩ := old_bound p ok pt
  let n := fun j : Input => width (j.val.1++[j.val.2])
  let z := fun j : Input => encode (Hist ρ f j)
  have inpBound : ∀ j : Input, width (Hist ρ f j) ≤ (bound + Poly.var + 1).atN (n j) := by
    intro j
    have lo := u _ (calendar_prefix j.property)
    have hi := bound.mono (sub_width (List.sublist_append_left j.val.1 [j.val.2]))
    have w := width_mem (show j.val.2 ∈ j.val.1++[j.val.2] by simp)
    change width (_,_) ≤ bound.atN (n j)+n j+1
    rw [width_pair]; unfold n; omega
  have data : Ready n z (Hist ρ f) := Ready.id ⟨_,inpBound⟩
  have inp : Ready n z (fun j => j.val) :=
    (data.fst.fst.pair data.snd).same (fun j => by simp [saved_history])
  have rows := inp.fst.append (inp.snd.cons (inp.nil Job))
  have eff : Efficient f := generic pt
  obtain ⟨prev,hprev⟩ := memory_time p ok eff inp.fst (fun i => calendar_prefix i.property)
  have cmp := (prep_time ρ eff prev hprev).1.ratLt (job inp.snd).snd.fst
  have keep := (dataReady prev).snd.snd.snd.snd.isEmpty.not.and cmp
  obtain ⟨now,hnow⟩ := memory_time p ok eff rows (fun i => i.property)
  have clock := (prep_time ρ eff now hnow).1
  have path := plan_time eff (dataReady now).snd.snd.snd.snd hnow
  have once : Ready n z
      (fun i => next ρ (guarded (liftSites f)) (memory ρ f (i.val.1++[i.val.2]))) :=
    clock.pair path
  have out := rows.pair (keep.pair (once.pair
    ((drive_time clock path).pair (clock.ratAdd (walk_time (inp.const depot) path)))))
  obtain ⟨vm,q,go⟩ := output out
  refine ⟨vm,1+4*(bound+Poly.var+1)+5*q,?_⟩
  intro a x m
  let j : Input := ⟨(a,x),m⟩
  obtain ⟨k,h,b⟩ := go j
  refine ⟨k,h,?_⟩
  have w : (bytes (packet ρ f a x)).length ≤ k := h.writes
  have cap := inpBound j
  change 1+4*width (Hist ρ f j)+k+4*(bytes (packet ρ f a x)).length ≤
    1+4*((bound+Poly.var+1).atN (n j))+5*q.atN (n j)
  omega
-- The bit machine consumes its actual previous output. The only additional
-- input is a newly released row. The witness q is a history of installed
-- instructions for the proof, not information supplied to the machine.
inductive WireRun (vm : Machine) :
    List Job → Frame → Queue → Nat → Prop where
  | nil : WireRun vm [] vacant emptyQ (width vacant)
  | step {a : List Job} {x : Job} {old nextFrame : Frame} {q : Queue} {cost k : Nat} :
    WireRun vm a old q cost →
    vm.Sends (signal old x) k (bytes nextFrame) →
    nextFrame.2.1 = fires q x.time →
    x.time ≤ nextFrame.2.2.1.start →
    WireRun vm (a++[x]) nextFrame (roll q nextFrame.2.1 nextFrame.2.2)
      (cost + wireCharge (signal old x).length k (bytes nextFrame).length)

theorem wired (p : 1 ≤ ρ) (ok : Plain ρ f) (pt : StaticProgram f) :
    ∃ (vm : Machine) (poly : Poly), ∀ A, Calendar A →
      ∃ c, WireRun vm A (retained ρ f A) (stateQ ρ f A) c ∧
        c ≤ poly.atN (inputBits A) := by
  obtain ⟨vm,q,go⟩ := wired_step p ok pt
  have all (a : List Job) (m : Calendar a) :
      ∃ c, WireRun vm a (retained ρ f a) (stateQ ρ f a) c ∧
        c ≤ width vacant + a.length*q.atN (width a) := by
    induction a using byEnd with
    | nil => exact ⟨_,.nil,by simp⟩
    | push a x ih =>
      obtain ⟨c,h,le⟩ := ih (calendar_prefix m)
      obtain ⟨k,run,b⟩ := go a x m
      have w := WireRun.step (nextFrame:=packet ρ f a x) h run (correct_fire ρ f a x)
        (new_alarm ρ f a x)
      have r := replace ρ f a x
      change roll _ (packet ρ f a x).2.1 _ = _ at r
      rw [r] at w
      rw [saved_packet]
      refine ⟨_,w,?_⟩
      have bigger := Nat.mul_le_mul_left a.length
        (q.mono (sub_width (List.sublist_append_left a [x])))
      rw [List.length_append,List.length_singleton,Nat.succ_mul]
      omega
  refine ⟨vm,(Poly.const (width vacant)+Poly.var*q).substP (9*Poly.var),?_⟩
  intro a m
  obtain ⟨c,h,b⟩ := all a m
  rw [Poly.subst_eval]
  refine ⟨c,h,Nat.le_trans ?_ ((Poly.const (width vacant)+Poly.var*q).mono (input_charge a))⟩
  exact Nat.le_trans b (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.le_of_succ_le (width_length _))) _)

theorem no_overlap (a : List Job) (x : Job) (ρ : Rat) (f : Solver)
    (m : Calendar (a++[x])) :
    (∀ v ∈ (stateQ ρ f (a++[x])).underway, v.1.start < x.time) ∧
    ∃ w, (stateQ ρ f (a++[x])).waiting = some w ∧ x.time ≤ w.1.start := by
  rw [← replace]
  refine ⟨?_,⟨_,rfl,new_alarm ρ f a x⟩⟩
  induction a using byEnd generalizing x with
  | nil =>
    simp [roll,stateQ,memory,init,script,retainOld]
  | push a y ih =>
    have prev := ih y (calendar_prefix m)
    have xy : y.time ≤ x.time :=
      (List.pairwise_append.mp m.ordered).2.2 y (by simp) x (by simp)
    rw [← replace]
    let q := roll (stateQ ρ f a) (retainOld ρ f a y) (packet ρ f a y).2.2
    have test : retainOld ρ f (a++[y]) x = fires q x.time := by
      rw [correct_fire,← replace]
    rw [test]
    intro v hv
    change v ∈ (if fires q x.time then q.underway ++ q.waiting.toList else q.underway) at hv
    split at hv
    · next yes =>
      rcases List.mem_append.mp hv with h|h
      · have := prev v h; grind
      · change v ∈ [(packet ρ f a y).2.2] at h
        rw [List.mem_singleton.mp h]
        exact of_decide_eq_true yes
    · have := prev v hv; grind

#print axioms no_overlap
#print axioms wired
end UnknownLocations.Cost
