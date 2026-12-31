import RP.SF165.Stop.Bids

/-! A market has one vertex of full original prize for each earlier class
and one for each still fresh vertex. The pin need not be a claimant. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F : Finset E} {L B S : Finset V} {x y : V}
    {p q : V → ℚ} {a b σ : ℚ}

structure Shop (V : Type) where
  keys : Finset V
  fresh : Finset V
  origin : Finset V
  prize : V → ℚ
  priority : V → ℕ
  allow : Bool
  weight : ℚ

structure Shop.Ok (m : Shop V) : Prop where
  o : m.keys ⊆ m.origin
  f : m.fresh ⊆ m.keys
  nn : ∀ v, 0 ≤ m.prize v
  pos : ∀ v ∈ m.keys, 0 < m.prize v
  low : 0 ≤ m.weight
  high : m.weight ≤ 1

abbrev Lot (V E : Type) := (Finset E × Finset V) × ℚ × ℚ

namespace Shop
variable {m : Shop V} {w : Lot V E}

/-- Full and current peak caps appear in this order throughout. -/
def fee (m : Shop V) (a b : ℚ) := (1-m.weight)*a + m.weight*b

def ask (m : Shop V) (g : Net V E D) (w : Lot V E) :=
  g.bill w.1.1 + m.fee w.2.1 w.2.2

def pinOK (m : Shop V) (u : V) (a b : ℚ) : Prop :=
  0 ≤ b ∧ b ≤ a ∧ (a = b ∨ (m.allow = true ∧ u ∈ m.origin ∧ m.prize u ≤ b))

def fit (m : Shop V) (u : V) (a b : ℚ) (x : V) : Prop :=
  m.prize x ≤ a ∧ (b < m.prize x → x ∈ m.fresh ∧ m.priority x ≤ m.priority u)

structure Valid (m : Shop V) (g : Net V E D) (N : Finset E) (w : Lot V E) : Prop where
  items : w.1.1 ⊆ N
  keys : w.1.2 ⊆ m.keys
  connected : g.joins w.1.1 w.1.2
  nonneg : 0 ≤ w.2.2
  order : w.2.2 ≤ w.2.1
  cap : ∀ v ∈ w.1.2, m.prize v ≤ w.2.1
  grant : ∀ v ∈ w.1.2, w.2.2 < m.prize v →
    m.allow = true ∧ v ∈ m.fresh ∧
      ∃ u ∈ m.origin, m.priority v ≤ m.priority u ∧ m.prize u ≤ w.2.2 ∧ g.walk w.1.1 v u

omit [DecidableEq V] [DecidableEq E] in
theorem fee_self (m : Shop V) (a : ℚ) : m.fee a a = a := by unfold fee; ring

omit [DecidableEq V] [DecidableEq E] in
theorem fee_nn (hm : m.Ok) (hb : 0 ≤ b) (ha : b ≤ a) : 0 ≤ m.fee a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hm.high) (hb.trans ha)) (mul_nonneg hm.low hb)

omit [DecidableEq V] [DecidableEq E] in
theorem fee_mono (hm : m.Ok) {a' b' : ℚ} (ha : a ≤ a') (hb : b ≤ b') :
    m.fee a b ≤ m.fee a' b' :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hm.high))
    (mul_le_mul_of_nonneg_left hb hm.low)

omit [DecidableEq V] in
theorem ask_nn (hm : m.Ok) (h : m.Valid g N w) : 0 ≤ m.ask g w :=
  add_nonneg (g.bill_nn _) (fee_nn hm h.nonneg h.order)

def plain (m : Shop V) (F : Finset E) (S : Finset V) : Lot V E :=
  ((F,S),peak m.prize S,peak m.prize S)

omit [DecidableEq V] in
theorem plain_ok (hf : F ⊆ N) (hs : S ⊆ m.keys) (hc : g.joins F S) :
    m.Valid g N (m.plain F S) :=
  ⟨hf,hs,hc,peak_nn _ _,le_rfl,fun _ hv => le_peak _ hv,
    fun _ hv h => (h.not_ge (le_peak _ hv)).elim⟩

omit [DecidableEq V] [DecidableEq E] in
theorem plain_fee (m : Shop V) (g : Net V E D) (F : Finset E) (S : Finset V) :
    m.ask g (m.plain F S) = g.bill F + peak m.prize S := by
  unfold ask plain
  rw [fee_self]

omit [DecidableEq V] in
theorem pinned_ok (hx : m.pinOK x a b) (hf : F ⊆ N)
    (hs : S ⊆ m.keys) (hw : ∀ v ∈ S, g.walk F x v) (hr : ∀ v ∈ S, m.fit x a b v) :
    m.Valid g N ((F,S),a,b) := by
  refine ⟨hf,hs,fun _ hi _ hj => g.walk_trans (g.walk_symm (hw _ hi)) (hw _ hj),
    hx.1,hx.2.1,fun _ hv => (hr _ hv).1,?_⟩
  intro v hv h
  have hl : b < a := h.trans_le (hr v hv).1
  obtain ⟨ha,hu,hm⟩ := hx.2.2.resolve_left hl.ne'
  exact ⟨ha,((hr _ hv).2 h).1,x,hu,((hr _ hv).2 h).2,hm,g.walk_symm (hw _ hv)⟩

def single (m : Shop V) (x : V) : Lot V E := ((∅,{x}),m.prize x,m.prize x)

omit [DecidableEq V] in
theorem single_ok (hm : m.Ok) (hx : x ∈ m.keys) :
    m.Valid g N (m.single x) := by
  refine pinned_ok (x:=x) ⟨hm.nn _,le_rfl,.inl rfl⟩ (empty_subset _) (singleton_subset_iff.mpr hx) ?_ ?_
  · intro v hv
    rw [mem_singleton.mp hv]
    exact g.walk_self ..
  intro v hv
  rw [mem_singleton.mp hv]
  exact ⟨le_rfl,fun h => (lt_irrefl _ h).elim⟩

omit [DecidableEq V] [DecidableEq E] in
theorem single_fee (m : Shop V) (g : Net V E D) (x : V) :
    m.ask g (m.single x) = m.prize x := by
  unfold ask single
  rw [fee_self,bill_empty,zero_add]

end Shop

end
end R65.Stop
