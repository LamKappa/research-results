import OBP.Model
import Mathlib.Data.Multiset.Replicate

-- Version 2 exposes the reusable lemmas for the size-restricted proof.
/-! # The four possible stopping patterns of a phase

The relation records loads in reverse opening order and the two multisets
of sizes sent to new and to old bins. Only one possible next state for
each presented size is required. In particular the rule need not reuse
a bin when it can.
-/

namespace OBP

/-- Extend the current phase by a legal size, recording a new opening or
a load increase at some position that has enough capacity. -/
def ExtendsPhase (S : List ℝ → Multiset ℝ → Multiset ℝ → Prop) : Prop :=
  ∀ {L A B}, S L A B → ∀ x : ℝ, 0 < x → x ≤ 1 →
    S (x :: L) (x ::ₘ A) B ∨
    ∃ p b t, L = p ++ b :: t ∧ b + x ≤ 1 ∧ S (p ++ (b + x) :: t) A (x ::ₘ B)

section
variable {S : List ℝ → Multiset ℝ → Multiset ℝ → Prop}
  {L : List ℝ} {A B : Multiset ℝ}

theorem forceFresh (step : ExtendsPhase S) (h : S L A B)
    (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) (blocked : ∀ u ∈ L, 1 < u + x) :
    S (x :: L) (x ::ₘ A) B := by
  rcases step h x hx hx' with hn | ⟨p, b, t, eq, fit, _⟩
  · exact hn
  · exact ((blocked b (by rw [eq]; simp)).not_ge fit).elim

theorem newestOrFresh (step : ExtendsPhase S) {u : ℝ}
    (h : S (u :: L) A B) (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1)
    (blocked : ∀ v ∈ L, 1 < v + x) :
    S (x :: u :: L) (x ::ₘ A) B ∨ S ((u + x) :: L) A (x ::ₘ B) := by
  rcases step h x hx hx' with hn | ⟨p, b, t, eq, fit, hr⟩
  · exact .inl hn
  cases p with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact .inr hr
  | cons w ws =>
    have hb : b ∈ L := by rw [(List.cons.inj eq).2]; simp
    exact ((blocked b hb).not_ge fit).elim

/-- Stop at the second opening or fill the prescribed tiny prefix. -/
theorem tinyPrefix (step : ExtendsPhase S) (start : S [] 0 0)
    {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (n : ℕ) :
    (∃ L, ∃ k < n, S L (q ::ₘ q ::ₘ 0) (Multiset.replicate k q)) ∨
    S [((n : ℝ) + 1) * q] (q ::ₘ 0) (Multiset.replicate n q) := by
  induction n with
  | zero =>
    right
    simpa using forceFresh step start q hq hu (by simp)
  | succ n ih =>
    rcases ih with ⟨L, k, hk, h⟩ | h
    · exact .inl ⟨L, k, Nat.lt_succ_of_lt hk, h⟩
    rcases newestOrFresh step h q hq hu (by simp) with hs | hs
    · exact .inl ⟨_, n, Nat.lt_succ_self n, hs⟩
    right
    rw [Nat.cast_succ, add_mul, one_mul]
    exact hs

end

/-- Present a tiny prefix of at most `n+1` items, then as much of the
sequence `b,y,b,z,c` as is needed. The conclusion lists, in order, the
early second opening and the three medium-item outcomes. -/
theorem phase (S : List ℝ → Multiset ℝ → Multiset ℝ → Prop)
    (start : S [] 0 0) (step : ExtendsPhase S)
    (q : ℝ) (n : ℕ) (hq : 0 < q) (hu : q ≤ 1/39)
    (hn : ((n : ℝ) + 1) * q = 2/3 + 4*q) :
    let b := 1/3 - 2*q
    let y := 1/3 + 6*q
    let z : ℝ := 1/3
    let c := 1/3 + 3*q
    ∃ L, (∃ k < n, S L (q ::ₘ q ::ₘ 0) (Multiset.replicate k q)) ∨
      S L (y ::ₘ b ::ₘ q ::ₘ 0) (Multiset.replicate n q) ∨
      S L (z ::ₘ b ::ₘ b ::ₘ q ::ₘ 0) (y ::ₘ Multiset.replicate n q) ∨
      S L (c ::ₘ b ::ₘ b ::ₘ q ::ₘ 0) (z ::ₘ y ::ₘ Multiset.replicate n q) := by
  intro b y z c
  rcases tinyPrefix step start hq (by linarith) n with ⟨L, h⟩ | h
  · exact ⟨L, .inl h⟩
  rw [hn] at h
  have hb := forceFresh step h b (by dsimp [b]; linarith) (by dsimp [b]; linarith)
    (by simp [b]; linarith)
  rcases newestOrFresh step hb y (by dsimp [y]; linarith) (by dsimp [y]; linarith)
    (by simp [y]; linarith) with hy | hy
  · exact ⟨_, .inr (.inl hy)⟩
  rw [show b + y = 2/3 + 4*q by dsimp [b, y]; ring] at hy
  have hb' := forceFresh step hy b (by dsimp [b]; linarith) (by dsimp [b]; linarith)
    (by simp [b]; linarith)
  rcases newestOrFresh step hb' z (by norm_num [z]) (by norm_num [z])
    (by simp [z]; linarith) with hz | hz
  · exact ⟨_, .inr (.inr (.inl hz))⟩
  have hc := forceFresh step hz c (by dsimp [c]; linarith) (by dsimp [c]; linarith)
    (by simp [b, z, c]; constructor <;> linarith)
  exact ⟨_, .inr (.inr (.inr hc))⟩

end OBP
