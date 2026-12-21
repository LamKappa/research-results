import Word3.OrbitAsymptotic

/-!
Translation and readout. Each valid numeric pair has one word in a given
batch. The first-cover test is separate from the provider condition.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Orbit
open scoped Classical

variable {G T H A B : Type*} [Fintype G] [Fintype T] [Fintype H] [Fintype A] [Fintype B]
variable [DecidableEq G] [DecidableEq T] [DecidableEq H] [DecidableEq A] [DecidableEq B]
variable [AddCommGroup T] [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) B]
variable {k : ℕ} (b : Block G T H A B k)

abbrev Mark (G : Type*) (k : ℕ) := Tag k × Word G

def provider (z : Mark G k) : Prop :=
  valid p b.common b.row b.src b.design.1 (capacity H A B) (b.design.2 z.1) z.2

def decode (i : Fin b.batches) (z : Mark G k) : Numeric T H A B :=
  (b.tag z.1,payload p b.common b.row b.src (b.design.2 z.1) z.2) + b.offset i

def installed (i : Fin b.batches) (x : Numeric T H A B) : Prop :=
  x-b.offset i ∈ b.anchorSet p

def receiver (i : Fin b.batches) (x : Numeric T H A B) : Prop :=
  installed p b i x ∧ ∀ j < i, ¬ installed p b j x

theorem first_receiver (hb : Certified p b) (x : Numeric T H A B) :
    ∃! i, receiver p b i x := hb.first x

omit [Fintype T] in
theorem provider_sound (i : Fin b.batches) (z : Mark G k) (hz : provider p b z) :
    installed p b i (decode p b i z) := by
  unfold installed decode
  rw [add_sub_cancel_right,Block.anchorSet,anchors_mem]
  obtain ⟨x,hx,hw⟩ := (valid_iff _ _ _ _ _ _ _ _).mp hz
  refine ⟨z.1,rfl,?_⟩
  dsimp only
  rw [←hw,inverse_ok p b.common b.row b.src _ x (Finset.mem_filter.mp hx).1]
  exact hx

omit [Fintype T] [DecidableEq T] [DecidableEq A] [DecidableEq B] in
theorem provider_unique (i : Fin b.batches) (z z' : Mark G k)
    (hz : provider p b z) (hz' : provider p b z') (he : decode p b i z = decode p b i z') :
    z = z' := by
  rcases z with ⟨t,w⟩
  rcases z' with ⟨t',w'⟩
  obtain ⟨ht,hw⟩ := Prod.mk.inj (add_right_cancel he)
  have hh : t = t' := b.tag.injective ht
  subst t'
  have he' := congrArg (selected p b.common b.row b.src (b.design.2 t)) hw
  exact Prod.ext rfl (hz.1.symm.trans (he'.trans hz'.1))

omit [Fintype T] in
theorem provider_iff (i : Fin b.batches) (x : Numeric T H A B) :
    installed p b i x ↔ ∃! z : Mark G k, provider p b z ∧ decode p b i z = x := by
  constructor
  · intro hx
    rw [installed,Block.anchorSet,anchors_mem] at hx
    obtain ⟨t,ht,ha⟩ := hx
    let w := selected p b.common b.row b.src (b.design.2 t) (x-b.offset i).2
    have hw : provider p b (t,w) := (valid_iff _ _ _ _ _ _ _ _).mpr ⟨_,ha,rfl⟩
    have hdec : decode p b i (t,w) = x := by
      unfold decode
      apply (eq_sub_iff_add_eq).mp
      exact Prod.ext ht (inverse_ok p b.common b.row b.src _ _ (Finset.mem_filter.mp ha).1)
    exact ⟨(t,w),⟨hw,hdec⟩,fun z hz => provider_unique p b i _ _ hz.1 hw (hz.2.trans hdec.symm)⟩
  · rintro ⟨z,⟨hz,rfl⟩,_⟩
    exact provider_sound p b i z hz

omit [Fintype T] [DecidableEq T] [DecidableEq A] [DecidableEq B] in
theorem provider_address (i : Fin b.batches) (z : Mark G k) (hz : provider p b z) :
    let h := stem (decode p b i z).2 - stem (b.offset i).2
    rep b.design.1 z.2 ∈ reps p b.common b.design.1 (capacity H A B) h ∧
      move b.design.1 (number b.design.1 z.2) (rep b.design.1 z.2) = z.2 := by
  intro h
  have hh : h = header p b.common z.2 := by
    rw [header_split p b.common (b.design.2 z.1)]
    dsimp only [h,stem,decode,payload,Prod.snd_add,Prod.fst_add,encode,hashWord]
    abel
  rw [hh]
  exact ⟨rep_mem p hz.2.1 hz.2.2,address _ _⟩

/-- A batch vector, one index per block, is uniquely determined by taking
the first receiver separately in every coordinate. -/
theorem product_receivers (hb : Certified p b) {I : Type*} (x : I → Numeric T H A B) :
    ∃! ids : I → Fin b.batches, ∀ j, receiver p b (ids j) (x j) := by
  choose ids hid using fun j => (first_receiver p b hb (x j)).exists
  exact ⟨ids,hid,fun ids' he => funext fun j =>
    (first_receiver p b hb (x j)).unique (he j) (hid j)⟩

omit [Fintype T] in
theorem product_providers {I : Type*} (ids : I → Fin b.batches) (x : I → Numeric T H A B) :
    (∀ j, installed p b (ids j) (x j)) ↔
      ∃! z : I → Mark G k, ∀ j, provider p b (z j) ∧ decode p b (ids j) (z j) = x j := by
  constructor
  · intro hs
    have hu j := (provider_iff p b (ids j) (x j)).mp (hs j)
    choose z hz using fun j => (hu j).exists
    exact ⟨z,hz,fun z' hz' => funext fun j => (hu j).unique (hz' j) (hz j)⟩
  · rintro ⟨z,hz,_⟩ j
    rw [←(hz j).2]
    exact provider_sound p b _ _ (hz j).1

end Word3.Orbit
