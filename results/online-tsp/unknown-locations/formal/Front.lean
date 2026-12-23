import Device

namespace UnknownLocations.Cost
open OnlineRTSP.Stack OnlineRTSP.Bit
open OnlineRTSP (Machine Poly)

-- Signed rationals, explicit row tag and positive binary denominator.
def rowBits (x : Job) := 1 + digits x.id + bits x.time + space x.row
def inputBits : List Job → Nat
  | [] => 1
  | x :: xs => rowBits x + inputBits xs

theorem rat_charge (x : Rat) : width x + 1 ≤ 9*bits x := by
  have a := iwidth x.num
  have b := width_nat x.den
  change width (x.num,x.den) + 1 ≤ _
  rw [width_pair]
  simp only [bits,digits,OnlineRTSP.digits] at *
  omega

theorem row_charge (l : List Rat) : width l ≤ 9*space l := by
  induction l with
  | nil => simp [space,width_nil]
  | cons x xs ih =>
    have := rat_charge x
    rw [width_cons,space]; omega

theorem input_charge (l : List Job) : width l ≤ 9*inputBits l := by
  induction l with
  | nil => simp [inputBits,width_nil]
  | cons x xs ih =>
    have := row_charge x.row
    have := rat_charge x.time
    have u := (width_nat x.id).2
    rw [width_cons,inputBits,job_width]
    unfold rowBits digits
    unfold OnlineRTSP.digits at u
    omega

-- A transcript, not extra input. Bit strings passed across notifications
-- contain the retained rows and the new row. Output supplies the updated
-- rows, the previous alarm decision, and exactly one absolute-time panel.
-- Receipt, installation and readout of a panel are charged even if cancelled.
inductive Session (vm : Machine) : List Job → Queue → Nat → Prop where
  | nil : Session vm [] emptyQ 1
  | push {a : List Job} {x : Job} {old : Queue} {cost k : Nat} {flag : Bool} {new : Panel} :
    Session vm a old cost →
    vm.Sends (bytes (a,x)) k (bytes (a++[x],flag,new)) →
    flag = fires old x.time → x.time ≤ new.1.start →
    Session vm (a++[x]) (roll old flag new)
      (cost + fee (width (a,x)) k (width (a++[x],flag,new)))

variable {ρ : Rat} {f : Solver}

theorem session_program (p : 1 ≤ ρ) (ok : Plain ρ f) (pt : StaticProgram f) :
    ∃ (vm : Machine) (poly : Poly), ∀ A : List Job, Calendar A →
      ∃ c, Session vm A (stateQ ρ f A) c ∧ c ≤ poly.atN (inputBits A) := by
  obtain ⟨vm,q,solve⟩ := packet_machine p ok pt
  have all (A : List Job) (m : Calendar A) :
      ∃ c, Session vm A (stateQ ρ f A) c ∧
        c ≤ 1+A.length*(localBound q).atN (width A) := by
    induction A using byEnd with
    | nil => exact ⟨1,.nil,by simp⟩
    | push a x ih =>
      obtain ⟨c,before,old⟩ := ih (calendar_prefix m)
      obtain ⟨k,hk,bd⟩ := solve a x m
      have run := Session.push (new:=(packet ρ f a x).2.2) before hk (correct_fire ρ f a x) (new_alarm ρ f a x)
      rw [replace] at run
      refine ⟨_,run,?_⟩
      have out : width (packet ρ f a x) ≤ k := hk.writes
      have small : fee (width (a,x)) k (width (packet ρ f a x)) ≤
          (localBound q).atN (width (a++[x])) := by
        rw [←frame_size]
        change 1+4*width (a,x)+k+4*width (packet ρ f a x) ≤
          1+4*width (a,x)+5*q.atN (width (a,x))
        omega
      have wide : width a ≤ width (a++[x]) := sub_width (List.sublist_append_left ..)
      have bigger := Nat.mul_le_mul_left a.length ((localBound q).mono wide)
      rw [List.length_append,List.length_singleton,Nat.succ_mul]
      apply Nat.le_trans (Nat.add_le_add old small)
      omega
  refine ⟨vm,(1+Poly.var*localBound q).substP (9*Poly.var),?_⟩
  intro a m
  obtain ⟨c,h,b⟩ := all a m
  rw [Poly.subst_eval]
  refine ⟨c,h,Nat.le_trans ?_ ((1+Poly.var*localBound q).mono (input_charge a))⟩
  exact Nat.le_trans b (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.le_of_succ_le (width_length _))) _)

theorem visible_queue (A B : List Job) (ρ : Rat) (f : Solver) (t : Rat)
    (later : ∀ j ∈ B, t < j.time) :
    dispatch t (quiet (stateQ ρ f A)) =
    dispatch t (quiet (stateQ ρ f (A++B))) := by
  rw [silent,silent]
  unfold policy
  rw [cached,cached]
  exact (stable ρ f A B t later).symm

theorem session_read (A : List Job) (ρ : Rat) (f : Solver) :
    let instructions := quiet (stateQ ρ f A)
    instructions.map Prod.fst = (policy ρ f A).quiet.log ∧
    instructions.flatMap (fun v => v.2.1) = records (policy ρ f A).quiet.log ∧
    ∀ v ∈ instructions, v.2.2 = v.1.finish ∧ v.2.1 = v.1.records := by
  rw [silent]
  obtain ⟨x,y⟩ := script_eq (policy ρ f A).quiet.log
  refine ⟨x,y,?_⟩
  intro v hv
  obtain ⟨u,_,eq⟩ := List.mem_map.mp hv
  subst v
  exact ⟨rfl,rfl⟩

-- No test for end of input: "quiet" merely reads the installed alarm.
-- The service records and end time below come from those very commands.
def Guarantee (vm : Machine) (poly : Poly) (ρ : Rat) (f : Solver) (A : List Job) :=
  let q := stateQ ρ f A
  let instructions := quiet q
  let finish := (policy ρ f A).quiet.home
  (∃ c, Session vm A q c ∧ c ≤ poly.atN (inputBits A)) ∧
  Executed (instructions.map Prod.fst) finish ∧
  ((instructions.flatMap (fun v => v.2.1)).map UnknownLocations.Visit.job).Perm A ∧
  (∀ v ∈ instructions, v.2.2 = v.1.finish ∧ v.2.1 = v.1.records) ∧
  finish ≤ (1+ρ)*OPT A ∧
  (∀ B t, (∀ x ∈ B, t < x.time) →
      dispatch t instructions = dispatch t (quiet (stateQ ρ f (A++B)))) ∧
  (∀ B t, Calendar (A++B) → (∀ x ∈ B, t < x.time) →
      byTime t ((quiet (stateQ ρ f (A++B))).map Prod.fst) =
      byTime t (instructions.map Prod.fst))

theorem transfer_machine (p : 1 ≤ ρ) (ok : Plain ρ f) (pt : StaticProgram f) :
    ∃ vm poly, ∀ A, Calendar A → Guarantee vm poly ρ f A := by
  obtain ⟨vm,q,go⟩ := session_program p ok pt
  refine ⟨vm,q,?_⟩
  intro a m
  obtain ⟨feas,perm,_,cost,_⟩ := online_transfer p ok m
  obtain ⟨fs,log,panels⟩ := session_read a ρ f
  refine ⟨go a m,?_,?_,panels,cost,fun b t h => visible_queue a b ρ f t h,?_⟩
  · rw [fs]; exact feas
  · rw [log]; exact perm
  · intro b t mb later
    rw [(session_read (a++b) ρ f).1,fs]
    unfold policy
    rw [cached,cached]
    exact from_static_causal p ok m mb later

theorem deterministic_five_halves :
    ∃ vm poly, ∀ A, Calendar A →
      Guarantee vm poly (3/2) Static.solve A ∧
      2*(unknownTSP A).quiet.home ≤ 5*OPT A := by
  obtain ⟨vm,q,go⟩ := transfer_machine (by grind) Static.plain baseline_program
  exact ⟨vm,q,fun _ m => ⟨go _ m,(five_halves_unconditional m).2.2.2.1⟩⟩

#print axioms transfer_machine
#print axioms deterministic_five_halves
end UnknownLocations.Cost
