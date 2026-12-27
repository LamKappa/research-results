import Candidate.Timely

namespace OnlineRTSP
variable {n k : Nat} {d : Data n} {r s : Calendar n}

def msgBits : Option Rat → Bits
  | none => [false]
  | some q => true :: putRat q

def publicInput (d : Data n) (b : Seed k) (t : Rat) (o : Snapshot n) : Bits :=
  putNat n ++ tape (knownFields d) ++ packSeed b ++ putRat t ++
    (List.finRange n).flatMap (fun i => msgBits (o i))

def commandBits (t : Rat) (w : Log n) := putRat (alarm t) ++ putLog w

theorem request_same {r s : Calendar n} {t : Rat} (h : SameUntil r s t)
    (d : Data n) (b : Seed k) :
    publicInput d b t (Released r t) = publicInput d b t (Released s t) :=
  congrArg (publicInput d b t) (funext h)

theorem putLog_cancellable {t : Rat} {a b : Log n} (h : commandBits t a = commandBits t b) :
    a=b := putLog_unique _ _ (List.append_cancel_left h)

theorem msg_size (r : Calendar n) (t : Rat) (i : Fin n) :
    (msgBits (Released r t i)).length ≤ 1+(putRat (r i)).length := by
  unfold Released
  split <;> simp [msgBits,Nat.add_comm]

theorem msg_bound (r : Calendar n) (t : Rat) (l : List (Fin n)) :
    (l.flatMap (fun i => msgBits (Released r t i))).length ≤
      l.length + (tape (l.map r)).length := by
  induction l with
  | nil => simp
  | cons i is ih =>
    have v := msg_size r t i
    simp only [tape,List.length_cons,List.flatMap_cons,List.length_append,List.map_cons] at ih ⊢
    omega

def requestPoly (k : Nat) : Poly := 40*Poly.var + Poly.const k + 5

theorem request_width (d : Data n) (seed : Seed k) {j : Nat} {t : Rat}
    (h : Clock r j t) :
    (publicInput d seed t (Released r t)).length ≤ (requestPoly k).atN (inputBits d r) := by
  have bit := h.resources d
  have stamp := (width_bits t).2
  have msg := msg_bound r t (List.finRange n)
  have dim := request_bound d r
  let L := inputBits d r
  have x : L = (putNat n).length + ((tape (knownFields d)).length +
      (tape ((List.finRange n).map r)).length) := by
    simp only [L,inputBits,encodeInput,allFields,tape,List.flatMap_append,List.length_append]
  change _ ≤ 40*inputBits d r + k + 5
  simp only [publicInput,List.length_append,packSeed_size,size_putRat]
  rw [List.length_finRange] at msg
  unfold L at x
  omega

/-- Fixed program on a timed event channel. It reads the public buffer and
    emits a binary timer and action list. The channel commits commands
    strictly before its next interrupt. If all messages are present, the
    final buffer is played to completion. The word transmitted is charged
    in full even when it is partly superseded by intervening messages. -/
def channelCost (input output : Bits) (ticks : Nat) : Nat :=
  input.length + ticks + output.length + 1

inductive Execution (vm : Machine) (d : Data n) (seed : Seed k) (r : Calendar n) :
    Rat → Log n → Nat → Prop where
  | close {t plan ticks}
      (done : ClosedView (Released r t) = true)
      (ordered : Timely t plan)
      (trace : vm.Sends (publicInput d seed t (Released r t)) ticks (commandBits t plan)) :
      Execution vm d seed r t plan
        (channelCost (publicInput d seed t (Released r t)) (commandBits t plan) ticks)
  | part {t plan ticks w e}
      (openJobs : ¬ClosedView (Released r t) = true)
      (ordered : Timely t plan)
      (trace : vm.Sends (publicInput d seed t (Released r t)) ticks (commandBits t plan))
      (rest : Execution vm d seed r (wake r t) w e) :
      Execution vm d seed r t (before (wake r t) plan ++ w)
        (channelCost (publicInput d seed t (Released r t)) (commandBits t plan) ticks + e)

theorem Execution.unique {vm : Machine} {seed : Seed k} {t : Rat}
    {w w' : Log n} {e e' : Nat}
    (h : Execution vm d seed r t w e) (h' : Execution vm d seed r t w' e') :
    w=w' ∧ e=e' := by
  induction h generalizing w' e' with
  | close done _ p =>
    cases h' with
    | close _ _ q =>
      obtain ⟨rfl,f⟩ := p.unique q
      have := putLog_cancellable f
      grind
    | part more => contradiction
  | part unset _ p tail ih =>
    cases h' with
    | close => contradiction
    | part _ _ q r =>
      obtain ⟨rfl,f⟩ := p.unique q
      have := putLog_cancellable f
      obtain ⟨a,b⟩ := ih r
      grind

theorem Execution.ordered {vm : Machine} {seed : Seed k} {t : Rat} {w : Log n} {e : Nat}
    (h : Execution vm d seed r t w e) (time : 0 ≤ t) : Timely t w := by
  induction h with
  | close _ ok _ => exact ok
  | part _ ok _ _ ih =>
    have v := Rat.le_of_lt (wake_spec r time).1
    exact ok.splice v (ih (Rat.le_trans time v))

theorem Execution.sent_in_time {vm : Machine} {seed : Seed k} {t : Rat} {w : Log n} {e : Nat}
    (h : Execution vm d seed r t w e) (time : 0 ≤ t) :
    ∀ a ∈ w, t ≤ a.atTime := (h.ordered time).starts

/-- One and the same finite, deterministic machine must output all
    windows. This proposition does not give the machine the input length,
    the terminal calendar, the remaining fuel or an optimal witness. -/
def Implements (vm : Machine) (p : Policy k) (q : Poly) : Prop :=
  ∀ {n : Nat} (d : Data n) (seed : Seed k) (r : Calendar n), Valid r →
    ∀ (j : Nat) (t : Rat), Clock r j t →
    ∃ steps, vm.Sends (publicInput d seed t (Released r t)) steps
        (commandBits t (preview (p d seed) t (Released r t))) ∧
      steps ≤ q.atN (publicInput d seed t (Released r t)).length

def phasePoly (k : Nat) (q : Poly) : Poly :=
  requestPoly k + 2*(q.substP (requestPoly k)) + 1
def runningPoly (k : Nat) (q : Poly) : Poly :=
  Poly.const k + (2*Poly.var+1)*phasePoly k q

theorem block_charge {vm : Machine} {q : Poly} {seed : Seed k} {out : Bits}
    {j steps : Nat} {t : Rat} (clk : Clock r j t)
    (pr : vm.Sends (publicInput d seed t (Released r t)) steps out)
    (bd : steps ≤ q.atN (publicInput d seed t (Released r t)).length) :
    channelCost (publicInput d seed t (Released r t)) out steps ≤
       (phasePoly k q).atN (inputBits d r) := by
  have z := request_width d seed clk
  have a := q.mono z
  have b := pr.writes
  change _ ≤ (requestPoly k).atN (inputBits d r) +
    2*(q.substP (requestPoly k)).atN (inputBits d r) + 1
  rw [Poly.subst_eval]
  unfold channelCost
  omega

end OnlineRTSP
