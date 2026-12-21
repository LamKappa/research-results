import Word3.LinkUpdate
import Word3.LinkProbeCount

/-! The two real scans share both key programs. The first theorem
charges just the right hits, the second also charges all returned
tickets. Every change to the signed array uses the one-cell program. -/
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

variable (p0 : Layout dev f R T S) (persist : Stays f S P)
    (tab : Rows R L.right r (offerKey L A) rhs)
    (ts : Rows T (tickets L g) l (storedKey L A g) left)
    (order : ((List.range M).map req).Perm (requests L g).toList)
    (prep₁ prep₂ : Code) (d₁ d₂ : ℕ)
    (first : ∀ i < M, Ask P dev f prep₁ d₁ i (r.value (askKey L A τ g (req i))))
    (next : ∀ i < M, ∀ j < R.N, rhs j ∈ L.right →
      offerKey L A (rhs j) = askKey L A τ g (req i) →
      AskPair P dev f prep₂ d₂ i j (l.value (known L A τ g (req i,rhs j))))

include p0 persist tab ts order first next

omit [DecidableEq U] in
theorem read_counts (fit : Fits dev.limit m) (w : Warm P dev R T m)
    (h18 : m 18 = M) (h19 : m 19 = z)
    (budget : z + (returns L A τ g).card ≤ dev.limit) :
    Achieves dev (countPass prep₁ prep₂) m
      (passTime R T d₁ d₂ (requests L g).card (hits L A τ g).card)
      fun n => Warm P dev R T n ∧ n 18 = 0 ∧
        n 19 = ((z + (returns L A τ g).card:ℕ):ℤ) ∧ Fits dev.limit n := by
  have := p0.low
  have := p0.spaceR.1
  have := p0.arr.1
  exact count_probe L A τ g r l _ (p0.quiet persist) (p0.steady persist)
    p0.right p0.left (by omega) (by omega) tab ts order prep₁ prep₂ d₁ d₂
    (fun i hi => p0.first persist (first i hi))
    (fun i hi j hj hm he => p0.pair persist (next i hi j hj hm he))
    fit w h18 h19 (by rw [count_eq];exact budget)

theorem read_changes (check : Code) (d₃ δ : ℕ)
    (accept : Returned α U g → Prop) (key : Returned α U g → J)
    (fa fb : α → ℤ)
    (step : ∀ i < M, ∀ j < R.N, rhs j ∈ L.right →
      offerKey L A (rhs j) = askKey L A τ g (req i) →
      ∀ e < T.N, left e ∈ tickets L g →
      storedKey L A g (left e) = known L A τ g (req i,rhs j) →
      Extract P dev f S check d₃ i j e δ (accept ((req i,rhs j),left e))
        (key ((req i,rhs j),left e)) (fa (left e).1) (fb (rhs j)))
    (v : State J) (fit : Fits dev.limit m) (w : Warm P dev R T m)
    (held : Held S v m) (h18 : m 18 = M)
    (budget : v.1 + δ * (returns L A τ g).card ≤ dev.limit) :
    Achieves dev (fullPass prep₁ prep₂ (update check)) m
      (fullTime R T d₁ d₂ (d₃+71) (requests L g).card (hits L A τ g).card
        (returns L A τ g).card)
      fun n => Warm P dev R T n ∧ Held S (v+∑ q ∈ returns L A τ g,
        effect δ (accept q) (key q) (fa q.2.1) (fb q.1.2)) n ∧ n 18 = 0 ∧ Fits dev.limit n := by
  have := p0.low
  have := p0.spaceR.1
  have := p0.arr.1
  let act := fun q : Returned α U g => effect δ (accept q) (key q) (fa q.2.1) (fb q.1.2)
  rw [←count_eq L A τ g r l] at budget
  have h := run_full (Buffering P dev R T S) Prod.fst p0.right p0.left
    (by omega) (by omega) tab ts (requests L g) req order (askKey L A τ g)
    (fun a u => known L A τ g (a,u)) prep₁ prep₂ (update check) d₁ d₂ (d₃+71) δ
    (fun a u e => act ((a,u),e)) (p0.live_steady persist)
    (p0.calm persist _ (.inl rfl)) (p0.calm persist _ (.inr rfl)) (fun _ _ _ _ => le_rfl)
    (fun i hi => p0.first_buffer persist (first i hi))
    (fun i hi j hj hm he => p0.pair_buffer persist (next i hi j hj hm he))
    (fun i hi j hj hm he u hu _ e hg ht hf =>
      p0.update_run persist (step i hi j hj hm he e hg ht hf) u hu)
    v fit ⟨w,held⟩ h18 budget
  rw [match_lengths L A τ g r] at h
  change Achieves dev _ m (fullTime _ _ _ _ _ _ _ (countOnly L A τ g r l))
    (fun n => Buffering P dev R T S (v+expand L A τ g r l act) n ∧ _) at h
  rw [count_eq,expand_eq] at h
  exact h.imp fun _ h => ⟨h.1.1,h.1.2,h.2⟩

end Word3.Probe.Link
