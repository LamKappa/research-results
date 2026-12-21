import Word3.LinkCommit
import Word3.ProbeWork

/-! A charge for an actual machine pass in units of the earlier
mathematical event count. Gaps in the radix search are harmless, since
each invocation accounts for at least one event. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe.Link
open Ram Trie Finset
open scoped Classical

variable {α F D U K Y : Type} {p d : ℕ} [Fact p.Prime]
    [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y]
    (L : Lanes α (Direct p d) F D Y) (A : Adapter F D U K)
    (τ : Origin d) (g : Name p d)
    (r : Codec (Direct p d × K)) (l : Codec (Entry (Direct p d) F D Y))
    [Fintype U] [DecidableEq α] [DecidableEq K] [DecidableEq U]
    [DecidableEq F] [DecidableEq D] [DecidableEq Y]

variable {dev : Device} {R T : Spec} {m : Store} {M z f : ℕ}
    {req : ℕ → Request α g} {rhs : ℕ → α} {left : ℕ → Ticket α U g}
    {J : Type} {S : Array J} {P : Store → Prop}

theorem directory_min {X H : Type} (c : Codec H) (s : Finset X) (f : X → H) :
    1+s.card ≤ (Radix.directory c s f).visits := by
  have a (n : ℕ) (xs : List X) :
      1+xs.length ≤ (Radix.build n (c.value ∘ f) xs).visits := by
    cases n with
    | zero => exact le_rfl
    | succ n =>
      cases xs with
      | nil => exact le_rfl
      | cons x xs => rw [Radix.build];dsimp only;omega
  simpa only [length_toList,Radix.directory] using a c.width s.toList

theorem event_min (full : Bool) :
    2 + L.right.card + (tickets (U:=U) L g).card + (requests L g).card +
      (hits L A τ g).card + (if full then (returns L A τ g).card else 0) ≤
      effort L A τ g r l full := by
  have h1 := directory_min r L.right (offerKey L A)
  have h2 := directory_min l (tickets L g) (storedKey L A g)
  rw [effort,grouping,walks,scan_eq,expand_eq,sum_const,smul_eq_mul,mul_one,
    sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  omega

def Charges.rate (w : Charges) (u v test : ℕ) :=
  4096*(1+u+v)+w.makeRight+w.makeLeft+w.askRight+w.askLeft+test

theorem price_base (w : Charges) (R T : Spec) (q h z d : ℕ) :
    w.trial R T q h = 1872 + R.N*(w.makeRight+3161+3978*R.d) +
      T.N*(w.makeLeft+3161+3978*T.d) + q*(w.askRight+781+1989*R.d) +
      h*(w.askLeft+927+1989*T.d) ∧
    w.correct R T d q h z = 1872 + R.N*(w.makeRight+3161+3978*R.d) +
      T.N*(w.makeLeft+3161+3978*T.d) + q*(w.askRight+781+1989*R.d) +
      h*(w.askLeft+914+1989*T.d) + z*(d+276) := by
  unfold Charges.trial Charges.correct launchTime primeTime bootTime fillTime installTime price
    passTime fullTime ticketTime inspectTime countTime
  constructor <;> ring

theorem price_rate (w : Charges) (R T : Spec) (q h z d : ℕ) :
    w.trial R T q h ≤ (2+R.N+T.N+q+h)*w.rate R.d T.d 0 ∧
    w.correct R T d q h z ≤ (2+R.N+T.N+q+h+z)*w.rate R.d T.d d := by
  rw [(price_base w R T q h z d).1,(price_base w R T q h z d).2]
  simp only [Nat.add_mul]
  unfold Charges.rate
  constructor
  · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (by omega) (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega)))
      (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))
  · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (by omega) (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega)))
      (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega)))
      (Nat.mul_le_mul_left _ (by omega))

variable {w : Kernel} {cost : Charges}

theorem pass_rate (h : Prepared L A τ g r l R T M req rhs left P dev f w cost)
    (test : ℕ) :
    cost.trial R T (requests L g).card (hits L A τ g).card ≤
      effort L A τ g r l false * cost.rate r.width l.width 0 ∧
    cost.correct R T test (requests L g).card (hits L A τ g).card (returns L A τ g).card ≤
      effort L A τ g r l true * cost.rate r.width l.width test := by
  obtain ⟨b,c⟩ := price_rate cost R T (requests L g).card (hits L A τ g).card
    (returns L A τ g).card test
  rw [h.tab.depth,h.ts.depth,h.tab.size,h.ts.size] at b c
  exact ⟨b.trans (Nat.mul_le_mul_right _ (by simpa using event_min L A τ g r l false)),
    c.trans (Nat.mul_le_mul_right _ (by simpa using event_min L A τ g r l true))⟩

end Word3.Probe.Link
