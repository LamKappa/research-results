import Front
import StaticCore.ReadSequence

namespace UnknownLocations.Sim
open OnlineRTSP (Machine Config Bits Poly Ins)
open OnlineRTSP.Bit OnlineRTSP.Stack
variable {m : Machine} {I : Type} {n : I → Nat} {s : I → Expr}

def tapes (c : Config m) := (List.finRange m.nr).map c.stacks
def tuple (c : Config m) := (c.pc,tapes c)
instance configCodec (m : Machine) : Codec (Config m) := ⟨fun c => encode (tuple c)⟩

theorem fixed_map {X Y : Type} [Codec Y] {f : I → X → Y} (l : List X)
    (bd : Bounded n (fun i => OnlineRTSP.Stack.weight (s i)))
    (h : ∀ x, Ready n s (fun i => f i x)) :
    Ready n s (fun i => l.map (f i)) := by
  induction l with
  | nil => exact PT.const bd .tip
  | cons a l ih => exact (h a).cons ih

theorem choose_fixed {k : Nat} {j : I → Fin k} {Y : Type} [Codec Y] {f : I → Fin k → Y} {y : I → Y}
    (h : Ready n s j) (base : Ready n s y)
    (go : ∀ x, Ready n s (fun i => f i x)) :
    Ready n s (fun i => f i (j i)) := by
  have loop (l : List (Fin k)) : Ready n s (fun i => if j i ∈ l then f i (j i) else y i) := by
    induction l with
    | nil => simpa using base
    | cons a l ih =>
      apply ((h.calc.eq (h.const a).calc).ite (go a) ih).same
      intro i; by_cases e : j i = a <;> simp [e]
  simpa using loop (List.finRange k)

variable {q : I → Config m}

theorem regs (h : Ready n s q) : Ready n s (fun i => tuple (q i)) := h

theorem stack (h : Ready n s q) (x : Fin m.nr) :
    Ready n s (fun i => (q i).stacks x) := by
  apply (regs h).snd.indexOf (h.const x.val) (h.nil Bool)
  intro i; simp [tuple,tapes]

theorem mkConfig {pc : I → Fin m.nq} {g : I → Fin m.nr → Bits}
    (p : Ready n s pc) (t : ∀ x, Ready n s (fun i => g i x)) :
    Ready n s (fun i => Config.mk (m:=m) (pc i) (g i)) :=
  p.pair (fixed_map (f:=g) (List.finRange _) p.input t)

theorem init_time {v : I → Bits} (m : Machine) (h : Ready n s v) :
    Ready n s (fun i => m.init (v i)) := by
  unfold Machine.init
  apply mkConfig (h.const _)
  intro x; by_cases e : x=m.input
  · simpa [e] using h
  · simpa [e] using h.nil Bool

def inst (c : Config m) : Ins m.nr m.nq → Config m
  | .stop => c
  | .push j b k => ⟨k,fun i => if i=j then b::c.stacks i else c.stacks i⟩
  | .pop j e z o =>
    let b := c.stacks j
    ⟨if b.isEmpty then e else if b.headD false then o else z,
      fun i => if i=j then b.tail else c.stacks i⟩

theorem inst_time (h : Ready n s q) (op : Ins m.nr m.nq) :
    Ready n s (fun i => inst (q i) op) := by
  cases op with
  | stop => exact h
  | push j b k =>
    apply mkConfig (h.const _)
    intro x; by_cases e : x=j
    · subst x;simpa using (h.const b).cons (stack h j)
    · simpa [e] using stack h x
  | pop j e z o =>
    have a := stack h j
    have pc := a.isEmpty.ite (a.const e) ((a.headD (a.const false)).ite (a.const o) (a.const z))
    apply mkConfig pc
    intro x; by_cases ex : x=j
    · subst x;simpa using a.tail
    · simpa [ex] using stack h x

def tick (c : Config m) := (m.step c).getD c

theorem tick_eq (c : Config m) : tick c = inst c (m.code c.pc) := by
  unfold tick Machine.step
  cases m.code c.pc with
  | stop | push => rfl
  | pop j e z o =>
    cases h : c.stacks j with
    | nil =>
      simp [inst,h]
      funext x;split <;> grind
    | cons b l => simp [inst,h]

theorem tick_time (h : Ready n s q) : Ready n s (fun i => tick (q i)) := by
  apply (choose_fixed (f:=fun i x => inst (q i) (m.code x)) (regs h).fst h
    (fun x => inst_time h _)).same
  intro i; exact (tick_eq _).symm

theorem halt_padded {q e : Config m} {steps fuel : Nat}
    (h : m.Runs q steps e) (bound : steps ≤ fuel) :
    repeatN tick q fuel = e := by
  induction h generalizing fuel with
  | @done c stop =>
    have stay (k) : repeatN tick c k = c := by
      induction k with
      | zero => rfl
      | succ i ih => rw [repeatN,ih];simp [tick,stop]
    exact stay fuel
  | next g _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [repeat_succ]
      simp only [tick,g,Option.getD_some]
      exact ih (by omega)

theorem tape_size (m : Machine) (v : Bits) (k : Nat) (i : Fin m.nr) :
    ((repeatN tick (m.init v) k).stacks i).length ≤ v.length+k := by
  induction k with
  | zero => simp only [repeatN,Machine.init];split <;> simp
  | succ j ih =>
    rw [repeatN,tick]
    cases h : m.step (repeatN tick (m.init v) j) with
    | none => exact Nat.le_trans ih (by omega)
    | some z =>
      exact Nat.le_trans (Machine.step_length m _ _ h i) (by omega)

def configCap (m : Machine) (a b : Nat) :=
  (4*m.nq+5) + ((4*(a+b)+1+1)*m.nr+1) + 1

theorem config_size (m : Machine) (v : Bits) {b j : Nat} (hj : j ≤ b) :
    width (repeatN tick (m.init v) j) ≤ configCap m v.length b := by
  let t := repeatN tick (m.init v) j
  have pc : width t.pc ≤ 4*m.nq+5 := by
    change width t.pc.val ≤ _
    have := width_small t.pc.val
    have := t.pc.isLt;omega
  have lim : ∀ x ∈ tapes t, width x ≤ 4*(v.length+b)+1 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have u : (t.stacks i).length ≤ v.length+j := tape_size m v j i
    have := (width_bits_nat (t.stacks i)).2
    omega
  change width (t.pc,tapes t) ≤ _
  have c := width_list lim
  rw [show (tapes t).length=m.nr by simp [tapes]] at c
  rw [width_pair,configCap]
  omega

theorem simulate {v w : I → Bits} {k : I → Nat}
    (src : Ready n s v) (fuel : Unary n s k)
    (exec : ∀ i, ∃ steps, m.Sends (v i) steps (w i) ∧ steps ≤ k i) :
    Ready n s w := by
  have bound : Bounded n (fun i => configCap m (v i).length (k i)) :=
    ((Bounded.const _ (4*m.nq+5)).plus
      (((((Bounded.const _ 4).times (src.lengthBound.plus fuel.bound)).plus
        (Bounded.const _ 2)).times (Bounded.const _ m.nr)).plus
        (Bounded.const _ 1))).plus (Bounded.const _ 1)
  have endState := fuel.loop (f:=fun _ => tick) (init_time m src).calc bound
    (fun _ _ le => config_size _ _ le) (fun _ _ _ _ t => (tick_time t.use).calc)
  apply (stack endState.use m.output).same
  intro i
  obtain ⟨t,⟨last,h,e⟩,le⟩ := exec i
  rw [halt_padded h le,e]

#print axioms simulate
end UnknownLocations.Sim
