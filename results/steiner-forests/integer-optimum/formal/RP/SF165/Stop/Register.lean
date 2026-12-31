import RP.SF165.Stop.Credit

/-! A bounded update loop. A full unit of demand has a fixed number
of copies. The missing copies will be supplied with singletons. -/

namespace R65.Stop.Units
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [DecidableEq V] {s b : Finset V} {l : List W} {w : W}
    {a : W → Finset V} {p : V → ℚ} {v : V} {d : V → ℕ} {c : ℚ}

structure Auction (V W : Type) where
  keys : Finset V
  price : V → ℚ
  area : W → Finset V
  cost : W → ℚ
  choose : (V → ℚ) → Option W
  solo : V → W

abbrev Register (V W : Type) := ℕ × List W × (V → ℕ)

namespace Auction
variable {A : Auction V W} {Valid : W → Prop} {r : Register V W}

structure Rules (A : Auction V W) (Valid : W → Prop) (c : ℚ) : Prop where
  pos : ∀ v ∈ A.keys, 0 < A.price v
  hit : ∀ q, (∀ v ∈ A.keys, q v ≤ A.price v) →
    ∀ w, A.choose q = some w →
      Valid w ∧ (A.area w).Nonempty ∧ A.area w ⊆ A.keys ∧
      (∀ v ∈ A.area w, Cfg.h*A.price v ≤ q v) ∧ A.cost w ≤ mass q (A.area w)
  miss : ∀ q, (∀ v ∈ A.keys, q v ≤ A.price v) → A.choose q = none →
    mass q A.keys ≤ c + 5*Cfg.h*mass A.price A.keys
  single : ∀ v ∈ A.keys, Valid (A.solo v) ∧ A.area (A.solo v) = {v} ∧
    A.cost (A.solo v) = A.price v

def score (A : Auction V W) (w : W) :=
  (1+Cfg.h/2)*mass A.price (A.area w) - A.cost w

def missCharge (A : Auction V W) (c : ℚ) :=
  c+(11*Cfg.h/2-1)*mass A.price A.keys

def seed (V W : Type) : Register V W := (0,[],fun _ => D)

def next (A : Auction V W) (r : Register V W) : Register V W :=
  if r.1 < copies then
    match A.choose (quote A.price r.2.2) with
    | none => (r.1+1,r.2.1,earn r.2.2)
    | some w => (r.1,w::r.2.1,spend r.2.2 (A.area w))
  else r

def run (A : Auction V W) : ℕ → Register V W
  | 0 => seed V W
  | n+1 => A.next (run A n)

def limit (A : Auction V W) := copies + A.keys.card*copies

structure Record (A : Auction V W) (Valid : W → Prop) (c : ℚ)
    (n : ℕ) (r : Register V W) : Prop where
  count_le : r.1 ≤ copies
  running : r.1 = copies ∨ n = r.1 + r.2.1.length
  kept : ∀ w ∈ r.2.1, Valid w ∧ (A.area w).Nonempty ∧ A.area w ⊆ A.keys
  debt : ∀ v ∈ A.keys,
    r.2.2 v ≤ D ∧ count A.area r.2.1 v + D ≤ r.2.2 v + r.1
  funds : reserve A.price A.keys r.2.2 ≤ Cfg.h/2*copies*mass A.price A.keys +
    total A.score r.2.1 + r.1*A.missCharge c

theorem Rule_start (A : Auction V W) (Valid : W → Prop) (c : ℚ) :
    A.Record Valid c 0 (seed V W) := by
  refine ⟨Nat.zero_le _,.inr rfl,by simp [seed],?_,?_⟩
  · simp [seed,count]
  simp [seed,initial,total]

variable {n : ℕ}

theorem Record.step (h : A.Record Valid c n r) (ha : A.Rules Valid c) :
    A.Record Valid c (n+1) (A.next r) := by
  have hn := h.count_le
  unfold next
  split
  next hl =>
    have hc := h.running.resolve_left hl.ne
    have hq : ∀ v ∈ A.keys, quote A.price r.2.2 v ≤ A.price v :=
      fun _ hv => price_cap (ha.pos _ hv).le _
    cases he : A.choose (quote A.price r.2.2) with
    | none =>
      refine ⟨hl,.inr ?_,h.kept,?_,?_⟩
      · dsimp only; omega
      · intro v hv
        obtain ⟨hl',hd'⟩ := h.debt v hv
        dsimp only [earn]
        omega
      have hr := failure (fun _ hv => (ha.pos _ hv).le) (ha.miss _ hq he)
      change _ ≤ _ + A.missCharge c at hr
      dsimp only
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hr,h.funds]
    | some w =>
      obtain ⟨hv,hnw,hsub,hp,hc'⟩ := ha.hit _ hq _ he
      refine ⟨hn,.inr ?_,?_,?_,?_⟩
      · dsimp only [List.length_cons]; omega
      · intro w' hw
        rcases List.mem_cons.mp hw with rfl|hw'
        · exact ⟨hv,hnw,hsub⟩
        exact h.kept _ hw'
      · intro v hv'
        obtain ⟨hl',hd'⟩ := h.debt v hv'
        dsimp only [spend]
        rw [cons]
        split
        next hmem =>
          have ht := enough (ha.pos v hv') (hp _ hmem)
          omega
        omega
      have hr := success hsub hc'
      dsimp only
      rw [charge_cons]
      have hw : A.score w = mass A.price (A.area w) - A.cost w +
          Cfg.h/2*mass A.price (A.area w) := by rw [score]; ring
      rw [hw]
      linarith only [hr,h.funds]
  next hl => exact ⟨hn,.inl (le_antisymm hn (not_lt.mp hl)),h.kept,h.debt,h.funds⟩

theorem Rules.records (h : A.Rules Valid c) (n : ℕ) :
    A.Record Valid c n (A.run n) := by
  induction n with
  | zero => exact Rule_start ..
  | succ n ih => exact ih.step h

theorem Record.supply (h : A.Record Valid c n r) (hv : v ∈ A.keys) :
    count A.area r.2.1 v ≤ r.1 := by
  obtain ⟨h1,h2⟩ := h.debt _ hv
  omega

theorem Record.finish (h : A.Record Valid c A.limit r) : r.1 = copies := by
  rcases h.running with h₀|h₀
  · exact h₀
  have hl : r.2.1.length ≤ A.keys.card*copies :=
    length_bound (a:=A.area) (fun w hw => (h.kept w hw).2)
      (fun _ hv => (h.supply hv).trans h.count_le)
  unfold limit at h₀
  have he := h.count_le
  omega

end Auction

end
end R65.Stop.Units
