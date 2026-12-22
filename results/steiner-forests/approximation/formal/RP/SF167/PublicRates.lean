import RP.SF167.Certificate
import RP.SF167.PriceBound

namespace R67.Price
noncomputable section
open Finset
open scoped Classical

def cap (preferred : Bool) := if preferred then r else R
def chooseKind (p : Bool) (s : ℚ) (alerted : Bool) : Kind :=
  if p then (if s < r then .priority else .capPri)
  else if s < r then .ordinary else if s < R then (if alerted then .alerted else .quiet) else .capOrd

def locality (p : Bool) (s f : ℚ) :=
  0 ≤ s ∧ s ≤ cap p ∧ 0 ≤ f ∧ f ≤ 1 ∧ (p=false → f=1)
def initial (T : Atlas) (p : Bool) (s f : ℚ) :=
  (read T (chooseKind p s false) s f).tariff

theorem covers {p rcv : Bool} {s f : ℚ} (h : locality p s f) :
    (root (chooseKind p s rcv)).In s f := by
  have hh : r ≤ R := Auction.rQ
  have hu := h.2.1
  cases p
  · have hf := h.2.2.2.2 rfl
    have hs := h.1
    unfold cap at hu
    simp only [chooseKind,Bool.false_eq_true,ite_false] at hu ⊢
    split_ifs <;> simp only [Box.In,root] <;> constructor <;>
      first | linarith | (refine ⟨?_,?_,?_⟩ <;> linarith)
  · have h₀ := h.1
    have h₁ := h.2.2.1
    have h₂ := h.2.2.2.1
    simp only [cap,chooseKind,ite_true] at hu ⊢
    split <;> simp only [Box.In,root] <;> (refine ⟨?_,?_,?_,?_⟩ <;> linarith)

theorem kind_pr (p : Bool) (s : ℚ) (h : Bool) : (chooseKind p s h).preferred = p := by
  cases p <;> simp only [chooseKind,Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> rfl

theorem initial_ok (T : Atlas) {p : Bool} {s f : ℚ} (h : locality p s f) (b : Bool) :
    (read T (chooseKind p s b) s f).tariff.valid (chooseKind p s b) := by
  have hj : State.A ∈ states (chooseKind p s b) := by unfold states;split <;> simp
  exact (certificate T (covers h) hj).valid

theorem same_tariff (T : Atlas) {p : Bool} {s f : ℚ} (h : locality p s f) (b : Bool) :
    (read T (chooseKind p s b) s f).tariff = initial T p s f := by
  have fixed (c : Bool) (hc : (chooseKind p s c).variableRate=false) :
      (read T (chooseKind p s c) s f).tariff = ⟨0,Q,Q,false⟩ := by
    have hv := initial_ok T h c
    obtain ⟨hg,hd,hn⟩ := hv.2.2.2.2.2.2.2 hc
    have h' : (read T (chooseKind p s c) s f).tariff.send = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      rw [hv.2.2.2.2.2.2.1 ht] at hc
      contradiction
    generalize (read T (chooseKind p s c) s f).tariff = v at hg hd hn h' ⊢
    cases v
    simp_all only
  unfold initial
  by_cases h₀ : p=true ∨ s < r
  · rcases h₀ with hp|hs
    · simp [chooseKind,hp]
    simp [chooseKind,hs]
  have h₁ (c : Bool) : (chooseKind p s c).variableRate=false := by
    push Not at h₀
    simp [chooseKind,h₀.1,h₀.2.not_gt]
    split_ifs <;> rfl
  exact (fixed b (h₁ b)).trans (fixed false (h₁ false)).symm

theorem base_range (T : Atlas) {p : Bool} {s f : ℚ} (hi : locality p s f) :
    let u := initial T p s f
    0 ≤ u.g ∧ u.g ≤ 2 ∧ 0 ≤ u.tax ∧ u.tax ≤ 2 ∧ 0 ≤ u.missing ∧ u.missing ≤ 2 := by
  obtain ⟨ha,hb,hc,hd,he,hf,_⟩ := initial_ok T hi false
  exact ⟨ha,hb,hc,hd,he,hf⟩

variable {I : Type}
structure Board (I : Type) where
  rows : Finset I
  eligible : Finset I
  sub : eligible ⊆ rows
  y : I → ℚ
  pos : ∀ i ∈ rows, 0 < y i
  pref : I → Bool
  f : I → ℚ
  s : I → ℚ
  prices : ∀ i ∈ rows, locality (pref i) (s i) (f i)
  arc : I → I → Prop
  self : ∀ i ∈ eligible, arc i i
  notice : I → I → Prop
  advances : ∀ i ∈ eligible, ∀ j ∈ rows, notice i j →
    arc i j ∧ (pref i=true → pref j=false)
  time : ∀ i ∈ eligible, pref i = true →
    (∑ j ∈ rows with notice i j, y j) ≤ f i*y i

namespace Board
variable [DecidableEq I] (M : Board I) (T : Atlas)
def base (i : I) := initial T (M.pref i) (M.s i) (M.f i)
def hit (A : Finset I) (j : I) := ∃ i ∈ A, M.arc i j
def state (A : Finset I) (j : I) : State :=
  if j ∈ A then .A else if j ∈ M.eligible then
    (if M.hit A j then .H else .L) else (if M.hit A j then .X else .N)
def send (A : Finset I) (i : I) := i ∈ A ∧ (M.base T i).send=true
def told (A : Finset I) (j : I) := ∃ i, M.send T A i ∧ M.notice i j
def kind (A : Finset I) (j : I) :=
  chooseKind (M.pref j) (M.s j) (decide (M.told T A j ∧ j ∈ M.eligible))
def act (A : Finset I) (j : I) :=
  (read T (M.kind T A j) (M.s j) (M.f j)).read (M.state A j)

omit [DecidableEq I] in
theorem hit_self {A : Finset I} (ha : A ⊆ M.eligible) {i : I} (hi : i ∈ A) :
    M.hit A i := ⟨_,hi,M.self i (ha hi)⟩

omit [DecidableEq I] in
theorem true_flag {i : I} (hi : i ∈ M.rows) (hs : (M.base T i).send = true) :
    M.pref i = true := by
  have hx := (initial_ok T (M.prices _ hi) false).2.2.2.2.2.2.1 hs
  rw [← kind_pr (M.pref i) (M.s i) false,hx]
  rfl

omit [DecidableEq I] in
theorem signal {A : Finset I} (ha : A ⊆ M.eligible) {j : I} (hj : j ∈ M.rows)
    (hu : M.told T A j) :
    M.hit A j ∧ M.pref j=false := by
  obtain ⟨i,⟨hi,he⟩,hn⟩ := hu
  have hh := M.advances i (ha hi) j hj hn
  exact ⟨⟨_,hi,hh.1⟩, hh.2 (M.true_flag T (M.sub (ha hi)) he)⟩

theorem usable_hit {A : Finset I} {j : I} (he : j ∈ M.eligible) (hh : M.hit A j) :
    M.state A j = .A ∨ M.state A j = .H := by
  by_cases h : j ∈ A <;> simp [state,h,he,hh]

theorem available {A : Finset I} (ha : A ⊆ M.eligible) {j : I} (hj : j ∈ M.rows) :
    M.state A j ∈ states (M.kind T A j) := by
  by_cases hu : M.told T A j ∧ j ∈ M.eligible
  · have hh := M.usable_hit hu.2 (M.signal T ha hj hu.1).1
    rcases hh with h|h <;> rw [h] <;> unfold states <;> split <;> simp
  have hk : M.kind T A j ≠ .alerted := by
    simp only [kind,decide_eq_false hu,chooseKind,Bool.false_eq_true,ite_false]
    split_ifs <;> simp
  simp [states,hk]
  cases M.state A j <;> simp

theorem paid {A : Finset I} (ha : A ⊆ M.eligible) {j : I} (hj : j ∈ M.rows) :
    Paid (M.kind T A j) (M.s j) (M.f j) (M.base T j) (M.state A j) (M.act T A j) := by
  have h := certificate T (covers (M.prices _ hj)) (M.available T ha hj)
  unfold act kind base
  rw [same_tariff T (M.prices _ hj)] at h
  exact h

end Board
end
end R67.Price
