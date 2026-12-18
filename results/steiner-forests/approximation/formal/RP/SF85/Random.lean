import RP.SF85.Dyadic
/-! §12.2. Every roll is a fresh uniform b-bit word at the actual state.
The cost functional is evaluated on the physical union along that branch. -/
namespace R85
open Finset
noncomputable section
inductive Lottery (X : Type) where
  | leaf (x : X)
  | roll (b : ℕ) (next : Fin (2^b) → Lottery X)

namespace Lottery
variable {X Y : Type}

def image (f : X → Y) : Lottery X → Lottery Y
  | .leaf x => .leaf (f x)
  | .roll b next => .roll b (fun i => image f (next i))

def always (p : X → Prop) : Lottery X → Prop
  | .leaf x => p x
  | .roll _ next => ∀ i, always p (next i)

def mean (p : X → ℚ) : Lottery X → ℚ
  | .leaf x => p x
  | .roll b next => (∑ i, mean p (next i)) / ((2^b:ℕ) : ℚ)

def consumes : ℕ → Lottery X → Prop
  | _, .leaf _ => True
  | k, .roll b next => b ≤ k ∧ ∀ j, consumes (k-b) (next j)

theorem always_image (x : Lottery X) (f : X → Y) (p : Y → Prop) :
    (x.image f).always p ↔ x.always (fun a => p (f a)) := by
  induction x with
  | leaf a => rfl
  | roll b next ih => simp only [image,always,ih]

theorem imply (x : Lottery X) {p q : X → Prop} (hp : x.always p)
    (h : ∀ a, p a → q a) : x.always q := by
  induction x with
  | leaf a => exact h a hp
  | roll b next ih => exact fun i => ih i (hp i)

theorem mean_image (x : Lottery X) (f : X → Y) (g : Y → ℚ) :
    (x.image f).mean g = x.mean (fun a => g (f a)) := by
  induction x with
  | leaf a => rfl
  | roll b next ih => simp only [image,mean,ih]

theorem mean_le (x : Lottery X) {f g : X → ℚ} {U : X → Prop}
    (hu : x.always U) (hle : ∀ a, U a → f a ≤ g a) :
    x.mean f ≤ x.mean g := by
  induction x with
  | leaf a => exact hle a hu
  | roll b next ih =>
    simp only [mean]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => ih i (hu i)) (by positivity)

theorem mean_add (x : Lottery X) (f : X → ℚ) (c : ℚ) :
    x.mean (fun a => c + f a) = c + x.mean f := by
  induction x with
  | leaf a => rfl
  | roll b next ih =>
    simp only [mean,ih,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn : ((2^b:ℕ):ℚ) ≠ 0 := by positivity
    field_simp

theorem budget_image (x : Lottery X) (f : X → Y) (k : ℕ) :
    (x.image f).consumes k ↔ x.consumes k := by
  induction x generalizing k with
  | leaf a => simp [image,consumes]
  | roll b next ih => simp only [image,consumes,ih]

theorem budget_mono (x : Lottery X) {k l : ℕ} (h : x.consumes k) (hk : k ≤ l) :
    x.consumes l := by
  induction x generalizing k l with
  | leaf a => trivial
  | roll b next ih =>
    rw [consumes] at h ⊢
    exact ⟨le_trans h.1 hk,fun i => ih i (h.2 i) (by omega)⟩

end Lottery

namespace Program
variable {V E D : Type} [DecidableEq E] (a : Program E) (g : Net V E D)

def random : ℕ → Finset E → Lottery (Finset E)
  | 0,P => .leaf (a.book P).stop
  | n+1,P => .roll (bits (a.book P).count) (fun j =>
    match (a.book P).draw j with
    | none => .leaf (a.book P).stop
    | some i => (random n (a.nextSet P i)).image (fun A => a.pay P i ∪ A))

theorem every_path (h : ∀ P, g.completes P (a.book P).stop) (n : ℕ) (P : Finset E) :
    (a.random n P).always (g.completes P) := by
  induction n generalizing P with
  | zero => exact h P
  | succ n ih =>
    rw [random,Lottery.always]
    intro j
    cases (a.book P).draw j with
    | none => exact h P
    | some i =>
      simp only [Lottery.always_image]
      exact Lottery.imply _ (ih (a.nextSet P i)) (fun _ hf => g.completes_add hf)

theorem bit_budget (K : ℕ) (h : ∀ P, (a.book P).count ≤ K) (n : ℕ) (P : Finset E) :
    (a.random n P).consumes (n * need K) := by
  induction n generalizing P with
  | zero => trivial
  | succ n ih =>
    have hb : bits (a.book P).count ≤ need K := by
      refine (bits_polynomial _).trans ?_
      unfold need
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (h P))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (h P)) (h P))
    rw [random,Lottery.consumes,Nat.succ_mul]
    refine ⟨by omega,?_⟩
    intro j
    cases (a.book P).draw j with
    | none => trivial
    | some i =>
      simp only [Lottery.budget_image]
      exact Lottery.budget_mono _ (ih (a.nextSet P i)) (by omega)

variable [Fintype E]
structure RandomChecked : Prop where
  serves : ∀ P, g.completes P (a.book P).stop
  stop_le : ∀ P, g.bill (a.book P).stop ≤ 2 * g.opt P
  mass_le : ∀ P i, (a.book P).mass i ≤ 1
  strict : ∀ P (i : a.Index P), P ⊂ a.nextSet P i
  drift : ∀ P, g.bill (a.book P).stop + p *
    (a.outcomes g P (fun i => g.opt (a.nextSet P i))).drift (g.opt P) ≤ (r-δ)*g.opt P


theorem expected (h : a.RandomChecked g) (n : ℕ) (P : Finset E)
    (hn : Fintype.card E ≤ n + P.card) :
    (a.random n P).mean g.bill ≤ r * g.opt P := by
  induction n generalizing P with
  | zero =>
    have he : (a.book P).count = 0 := by
      by_contra! h'
      let i : a.Index P := ⟨0,Nat.pos_of_ne_zero h'⟩
      have h1 := card_lt_card (h.strict P i)
      have h2 := card_le_univ (a.nextSet P i)
      omega
    have hh : IsEmpty (a.Index P) := by unfold Index; rw [he]; infer_instance
    have hd := h.drift P
    simp only [Outcomes.drift, univ_eq_empty, sum_empty, mul_zero,add_zero] at hd
    rw [random,Lottery.mean]
    linarith only [hd,mul_nonneg δ_pos.le (g.opt_nonneg P)]
  | succ n ih =>
    let f : Option (Fin (a.book P).count) → ℚ
      | none => g.bill (a.book P).stop
      | some i => g.bill (a.pay P i) + r*g.opt (a.nextSet P i)
    have hx : ∀ i, 0 ≤ f (some i) := fun i =>
      add_nonneg (g.bill_nn _) (mul_nonneg r_pos.le (g.opt_nonneg _))
    have hh := (a.book P).rounded_bound f (g.opt_nonneg P)
      (h.mass_le P) (h.stop_le P) hx (h.drift P)
    rw [random,Lottery.mean]
    refine le_trans ?_ hh
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro j _
    cases (a.book P).draw j with
    | none => exact le_rfl
    | some i =>
      simp only [Lottery.mean_image]
      have hw := a.every_path g h.serves n (a.nextSet P i)
      apply le_trans (Lottery.mean_le _ hw (fun S _ => g.union_le (a.pay P i) S))
      have hcard := card_lt_card (h.strict P i)
      rw [Lottery.mean_add]
      exact add_le_add_right (ih _ (by omega)) _

def totalRandom (es : List E) :=
  (a.random (Fintype.card E) g.free).image (g.finish es)

theorem random_result (h : a.RandomChecked g) (hg : g.possible) (es : List E)
    (hall : ∀ i, i ∈ es) :
    (a.totalRandom g es).always (fun x => ∃ H, x = some H ∧ g.serves H ∧ g.forest H) ∧
    (a.totalRandom g es).mean (fun x => g.bill (x.getD ∅)) ≤ (3377/2000)*g.opt ∅ := by
  have he := a.expected g h (Fintype.card E) g.free (by omega)
  rw [g.free_opt hg] at he
  have h1 := a.every_path g h.serves (Fintype.card E) g.free
  unfold totalRandom
  rw [Lottery.always_image,Lottery.mean_image]
  constructor
  · apply Lottery.imply _ h1
    intro A hA
    obtain ⟨hs,hf,_⟩ := g.prune_all es _ hA (fun i _ => hall i)
    exact ⟨_,by rw [Net.finish,ite_eq_left hg],hs,hf⟩
  · apply le_trans _ he
    apply Lottery.mean_le _ h1
    intro A hA
    obtain ⟨_,_,hc⟩ := g.prune_all es _ hA (fun i _ => hall i)
    rw [Net.finish,ite_eq_left hg]
    exact hc.trans ((g.union_le _ _).trans (by rw [g.free_zero,zero_add]))

end Program
end
end R85
