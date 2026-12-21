import Word3.RankCarryVisit

/-!
A reusable outer loop. Each visited pattern produces the original-position
projections and calls the specified instruction tree exactly once. Trace is
a proof of the intermediate states, not an array stored by the program.
-/

namespace Word3.Rank.AllCarries
open Word3.Ram Word3.Carry Raw
variable {p b d n κ h K s w i : ℕ} [hp : Fact p.Prime] {x : Instance} {m u : Store}

def body (p b κ K : ℕ) [Fact p.Prime] (consume : Code) :=
  Code.seq (visit p b κ K) (.seq consume bump)

def program (p b κ K : ℕ) [Fact p.Prime] (consume : Code) :=
  Code.seq (begin b κ) (.loop 2 (body p b κ K consume))

inductive Trace (x : Instance) (p b κ K n d s w : ℕ) [Fact p.Prime] (consume : Code) :
    ℕ → Store → Store → ℕ → Prop
  | done {m : Store} (finish : Header d (2^d) m) : Trace x p b κ K n d s w consume (2^d) m m 3
  | step {i : ℕ} {m a v z : Store} {t₁ t₂ t : ℕ} (hi : i < 2^d) (hm : Header d i m)
      (projection : Run (x.tape n) (inputWords n) s w (visit p b κ K) m a t₁)
      (seen : Seen p b (n^κ) K d x i m a)
      (process : Run (x.tape n) (inputWords n) s w consume a v t₂)
      (hv : Header d i v)
      (advance : Run (x.tape n) (inputWords n) s w bump v (updated d i v) 33)
      (rest : Trace x p b κ K n d s w consume (i+1) (updated d i v) z t) :
      Trace x p b κ K n d s w consume i m z (t₁+(t₂+33+1)+1+t+4)

variable {consume : Code} {t : ℕ}

theorem Trace.execution (h : Trace x p b κ K n d s w consume i m u t) (hs : 17 ≤ s) :
    Run (x.tape n) (inputWords n) s w (.loop 2 (body p b κ K consume)) m u t := by
  induction h with
  | done endstate => exact .stop (by omega) (by simpa using endstate.left)
  | step hi hm proj _ proc _ advance _ ih =>
    have hz : _ := hm.left
    have hr := Run.seq proj (Run.seq proc advance)
    exact .next (by omega) (by rw [hz]; omega) hr ih

theorem Trace.visited (h : Trace x p b κ K n d s w consume i m u t)
    (j : ℕ) (hij : i ≤ j) (hj : j < 2^d) :
    ∃ a y z t₁ t₂, Header d j a ∧
      Run (x.tape n) (inputWords n) s w (visit p b κ K) a y t₁ ∧
      Seen p b (n^κ) K d x j a y ∧
      Run (x.tape n) (inputWords n) s w consume y z t₂ ∧ Header d j z := by
  induction h with
  | done _ => omega
  | @step i m a v z t₁ t₂ t hi hm proj seen proc hv _ _ ih =>
    rcases eq_or_lt_of_le hij with rfl|h'
    · exact ⟨m,a,v,t₁,t₂,hm,proj,seen,proc,hv⟩
    · exact ih h'

theorem Trace.pattern (h : Trace x p b κ K n d s w consume 0 m u t) (q : Pattern d) :
    ∃ y z t₂,
      PositionRows p b (n^κ) K x q (Relocate.view 5 y) ∧
      Run (x.tape n) (inputWords n) s w consume y z t₂ ∧ Header d (bits q) z := by
  obtain ⟨_,y,z,_,t₂,_,_,seen,proc,hz⟩ := h.visited (bits q) (Nat.zero_le _) (bits_size q)
  exact ⟨y,z,t₂,by simpa only [pattern_bits] using seen.rows,proc,hz⟩

/-- The loop itself does not presume any solution, oracle result or
consumer running time. A consumer contract must supply actual Runs. -/
def Processes (x : Instance) (p b κ K n d s w : ℕ) [Fact p.Prime] (consume : Code)
    (fee : ℕ) (inv : ℕ → Store → Prop) : Prop :=
  ∀ i < 2^d, ∀ m a, Header d i m → inv i m → Seen p b (n^κ) K d x i m a →
    ∃ v t, Run (x.tape n) (inputWords n) s w consume a v t ∧ t ≤ fee ∧
      Header d i v ∧ inv (i+1) (updated d i v)

variable {fee : ℕ} {inv : ℕ → Store → Prop}

theorem iterate (hx : Admissible x n κ h) (init : Init p b κ K n d s w x)
    (client : Processes x p b κ K n d s w consume fee inv)
    (z : ℕ) (hi : i+z=2^d) (hm : Header d i m) (hs : inv i m) :
    ∃ out t, Trace x p b κ K n d s w consume i m out t ∧
      t ≤ z * (4*statedTime p b κ K n + 56 + fee) + 3 ∧ inv (2^d) out := by
  induction z generalizing i m with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    exact ⟨_,_,.done hm,by simp,hs⟩
  | succ z ih =>
    have hlt : i < 2^d := by omega
    obtain ⟨a,t₁,ra,ht₁,seen⟩ := visit_run hx init hlt hm
    obtain ⟨v,t₂,rv,ht₂,hv,hs'⟩ := client i hlt m a hm hs seen
    obtain ⟨rb,hh⟩ := bump_run (x.tape n) (inputWords n)
      (le_trans (by decide : 5 ≤ 17) init.regs) init.carries hlt hv
    obtain ⟨out,t,rest,hcost,hend⟩ := ih (by omega : i+1+z=2^d) hh hs'
    refine ⟨_,_,.step hlt hm ra seen rv hv rb rest,?_,hend⟩
    rw [Nat.succ_mul]
    omega

def time (p b κ K n d fee : ℕ) [Fact p.Prime] :=
  17*κ+74*d+251+2^d*(4*statedTime p b κ K n+56+fee)

theorem with_consumer (hx : Admissible x n κ h) (init : Init p b κ K n d s w x)
    (client : Processes x p b κ K n d s w consume fee inv)
    (hseed : ∀ v, Run (x.tape n) (inputWords n) s w (begin b κ) m v (17*κ+74*d+247) →
      Header d 0 v → inv 0 v) :
    ∃ v out t, Run (x.tape n) (inputWords n) s w (begin b κ) m v (17*κ+74*d+247) ∧
      Trace x p b κ K n d s w consume 0 v out t ∧
      Run (x.tape n) (inputWords n) s w (program p b κ K consume) m out (17*κ+74*d+247+t+1) ∧
      17*κ+74*d+247+t+1 ≤ time p b κ K n d fee ∧ inv (2^d) out := by
  have pp := (resources p b κ K d (total_le hx)).2.2.2.2.1
  have pw := pp.trans ((polylog_bound p K init.base init.count).trans
    ((short_time _ _ _ _ _).trans init.words))
  have hb₀ : b ≤ w := (Nat.le_mul_of_pos_left b (by decide : 0 < 4)).trans
    (init.prime.le.trans (DotRam.prime_width pw))
  obtain ⟨hM,_,hr⟩ := short_inputs p K init.base init.count (fun _ => false)
  obtain ⟨v,rv,hv⟩ := begin_run x init.regs init.base hb₀ (hM.trans init.words)
    (hr.trans init.words) init.count init.carries m
  obtain ⟨out,t,trace,ht,hout⟩ := iterate hx init client (2^d) (Nat.zero_add _) hv (hseed v rv hv)
  exact ⟨v,out,t,rv,trace,.seq rv (trace.execution init.regs),by unfold time;omega,hout⟩

end Word3.Rank.AllCarries
