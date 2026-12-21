import Word3.LinkVisit

/-! Decreasing physical pass loop. Its accumulator is a proof of the
actual contents of memory. The callback returns on the same machine
and is free to reuse all of its private region. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}
namespace Host
open Ram.Relocate

variable {P : X → Panel α b} {x : X} {B s z i j : ℕ}
    {D : Device} {m n : Store} {body : Ram.Code}

variable {V : Type} [AddCommMonoid V] {N c : ℕ}

def sumN (N : ℕ) (f : ℕ → V) := ((List.range N).map f).sum

theorem sumN_succ (N : ℕ) (f : ℕ → V) :
    sumN (N+1) f = f N + sumN N f := by
  simp [sumN,List.range_succ,add_comm]

def stepsTime (N work c : ℕ) := 3+565*N+32*(work*c)

def descend (body : Ram.Code) := Ram.Code.loop 16 (.seq (.atom (.bin 16 .sub 16 19)) body)

def Except16 (B s : ℕ) (m n : Store) :=
  n 0=m 0 ∧ ∀ j ≥ 9, j ≠ 16 → j<B ∨ B+s ≤ j → n j=m j

theorem Except16.quiet (h : Except16 B s m n) : Host.quiet B s m n :=
  fun _ h1 h2 h3 => h.2 _ h1 (by omega) h3

theorem Safe.change {r : ℕ} (ok : Safe D B m) (hr : r<B) (a : ℤ) :
    Safe D B (Ram.set m r a) :=
  fun i => by rw [view,set_ne _ _ (by omega)]; exact ok i

theorem visits (lo : 38 ≤ B) (r : Area D B s)
    (Q : V → Store → Prop) (charge : V → ℕ) (δ : ℕ)
    (cost counts : ℕ → ℕ) (change : ℕ → V)
    (stable : ∀ v m n, Q v m → (∀ j ≥ B, n j=m j) → Q v n)
    (consume : ∀ i < N, ∀ v, charge (v+change i) ≤ charge v + δ*counts i)
    (live : Store → Prop) (move : ∀ m n, live m → Except16 B s m n → live n)
    (run : ∀ i < N, ∀ v m, live m → Q v m → m 16 = (i:ℤ) →
      Safe D B m → charge v + δ*counts i ≤ D.limit →
      Achieves D body m (visitorCost (cost i * c)) fun n =>
        outer B s m n ∧ Safe D B n ∧ Q (v+change i) n)
    (v : V) (fit : Safe D B m) (st : live m) (q : Q v m)
    (room : charge v + δ*sumN N counts ≤ D.limit)
    (h16 : m 16=N) (h19 : m 19=1) (hN : N ≤ D.limit) :
    Achieves D (descend body) m (stepsTime N (sumN N cost) c) fun n =>
      Except16 B s m n ∧ Safe D B n ∧ Q (v+sumN N change) n ∧ n 16=0 := by
  have hs := r.space
  have hw := r.short
  induction N generalizing v m with
  | zero =>
    have hz : m 16=0 := h16
    exact ⟨_,_,.stop (by omega) hz,by simp [stepsTime,sumN],
      ⟨rfl,fun _ _ _ _ => rfl⟩,fit,by simpa [sumN] using q,hz⟩
  | succ i ih =>
    rw [sumN_succ,Nat.mul_add] at room
    let y := Ram.set m 16 (i:ℤ)
    have yi : Run D.input D.length D.words D.limit (.atom (.bin 16 .sub 16 19)) m y 16 := by
      have hi := Run.atom (input:=D.input) (m:=m) (s:=D.words) (w:=D.limit) (r:=D.length)
        (a:=.bin 16 .sub 16 19) (by simp only [Instr.access];omega)
        (by simp [Instr.value,Op.eval,h16,h19];omega)
      simpa [Instr.step,Instr.dest,Instr.value,Op.eval,h16,h19,y] using hi
    have keep : Except16 B s m y := ⟨set_ne _ _ (by decide),fun _ _ h _ => set_ne _ _ h⟩
    have ly := move _ _ st keep
    have qy : Q v y := stable _ _ _ q (fun _ _ => set_ne _ _ (by omega))
    obtain ⟨u,t₁,q₁,ht₁,o,f',qu⟩ := run i (Nat.lt_succ_self _) v y ly qy (set_same ..)
      (fit.change (by omega) _) (by omega)
    have ex : Except16 B s m u :=
      ⟨o.1.trans keep.1,fun j hj hj' k => (o.2 _ hj k).trans (keep.2 _ hj hj' k)⟩
    have hcons := consume i (Nat.lt_succ_self _) v
    obtain ⟨n,t₂,q₂,ht₂,op,f'',qn,zero⟩ :=
      ih (fun j hj => consume j (by omega)) (fun j hj => run j (by omega)) (v+change i) f'
        (move _ _ st ex) qu (by omega)
        ((o.low (by omega) _ (by decide) (by decide)).trans (set_same ..))
        ((ex.2 _ (by decide) (by decide) (.inl (by omega))).trans h19) (by omega)
    rw [sumN_succ,sumN_succ,←add_assoc]
    refine ⟨_,_,.next (by omega) (by omega) (yi.seq q₁) q₂,?_,
      ⟨op.1.trans ex.1,fun _ hj h' k => (op.2 _ hj h' k).trans (ex.2 _ hj h' k)⟩,f'',qn,zero⟩
    unfold stepsTime at ht₂ ⊢
    unfold visitorCost at ht₁
    rw [Nat.add_mul]
    omega

end Host
end Word3.Probe.Link
