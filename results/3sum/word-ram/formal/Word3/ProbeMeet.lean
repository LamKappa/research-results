import Word3.ProbeCaps

/-!
The two independent keys of a physical match. Each block records only its
overlap bits, padded to the fixed block shape. Flags force both side images
to exist and the receiving tag to equal the proposed tag.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe.Phys
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {G : Type} [Fintype G] [DecidableEq G] {k : ℕ}

abbrev Inter (I G : Type) := Bool × Bool × (I → Word G)

private def rowPattern {P : Type} [Fintype P] [DecidableEq P]
    (S T : Finset P) (u : ↥(Sᶜ) → Bool) (i : P) : Bool :=
  if h : i ∈ T \ S then u ⟨i,mem_compl.mpr (mem_sdiff.mp h).2⟩ else false

private def srcPattern {P : Type} [Fintype P] [DecidableEq P]
    (S T : Finset P) (v : ↥T → Bool) (i : P) : Bool :=
  if h : i ∈ T \ S then v ⟨i,(mem_sdiff.mp h).1⟩ else false

private theorem overlap {P : Type} [Fintype P] [DecidableEq P] (S T : Finset P)
    (u : ↥(Sᶜ) → Bool) (v : ↥T → Bool) :
    srcPattern S T v = rowPattern S T u ↔ Agree S T u v := by
  constructor
  · intro h i h0 h1
    have hi : i ∈ T \ S := mem_sdiff.mpr ⟨h1,h0⟩
    simpa only [srcPattern,rowPattern,dite_eq_left hi] using (congrFun h i).symm
  · intro h
    funext i
    by_cases hi : i ∈ T \ S
    · rw [srcPattern,rowPattern,dite_eq_left hi,dite_eq_left hi]
      exact (h i (mem_sdiff.mp hi).2 (mem_sdiff.mp hi).1).symm
    · simp only [srcPattern,rowPattern,dite_eq_right hi]

variable {T H A J I : Type} {n : ℕ} [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I n k) (g : Binary n) (t : I → Tag k)

abbrev Row (I T H A J : Type) := Hi I H A × Band I T J

def tagAt (x : Row I T H A J) (i : I) := (x.2 i).1 - (b.offset (ids i)).1

def rowAt (x : Row I T H A J) (i : I) :=
  ((x.1 i).1,(x.1 i).2,(x.2 i).2) - (b.offset (ids i)).2.1

def srcAt (y : Hi I H A) (i : I) := -(y i) - (b.offset (ids i)).2.2

def raw (x : Row I T H A J) (y : Hi I H A) (i : I) :=
  (rowAt b ids x i,srcAt b ids y i)

def rowInverse (x : Row I T H A J) (i : I) :=
  Function.invFun (encode p b.common b.row false (oldLayout b.design t i)) (rowAt b ids x i)

def srcInverse (y : Hi I H A) (i : I) :=
  Function.invFun (encode p b.common b.src true (newLayout b.design R g t i)) (srcAt b ids y i)

def rowEligible (x : Row I T H A J) : Prop :=
  ∀ i, tagAt b ids x i = b.tag (t i) ∧
    rowAt b ids x i ∈ sideImage p b.common b.row false (oldLayout b.design t i)

def srcEligible (y : Hi I H A) : Prop :=
  ∀ i, srcAt b ids y i ∈ sideImage p b.common b.src true (newLayout b.design R g t i)

def rowKey (x : Row I T H A J) : Inter I G :=
  (decide (rowEligible p b ids t x),true,fun i =>
    Function.curry (rowPattern (moved (oldLayout b.design t i) (offset b.design R g i))
      (source (newLayout b.design R g t i))
      (oldView (oldLayout b.design t i) (offset b.design R g i) (rowInverse p b ids t x i))))

def srcKey (y : Hi I H A) : Inter I G :=
  (true,decide (srcEligible p b ids R g t y),fun i =>
    Function.curry (srcPattern (moved (oldLayout b.design t i) (offset b.design R g i))
      (source (newLayout b.design R g t i))
      (newView (newLayout b.design R g t i) (srcInverse p b ids R g t y i))))

def Fits (x : Row I T H A J) (y : Hi I H A) : Prop :=
  ∀ i, tagAt b ids x i = b.tag (t i) ∧
    raw b ids x y i ∈ compatible p b.common b.row b.src (oldLayout b.design t i)
      (newLayout b.design R g t i) (offset b.design R g i)

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq T] in
theorem match_iff (x : Row I T H A J) (y : Hi I H A) :
    srcKey p b ids R g t y = rowKey p b ids R g t x ↔ Fits p b ids R g t x y := by
  simp only [srcKey,rowKey,Prod.mk.injEq,true_eq_decide_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨hr,hs,h⟩ i
    have he := congrArg Function.uncurry (congrFun h i)
    rw [Function.uncurry_curry,Function.uncurry_curry] at he
    exact ⟨(hr i).1, mem_filter.mpr ⟨mem_product.mpr ⟨(hr i).2, hs i⟩,
      (overlap _ _ _ _).mp he⟩⟩
  · intro h
    refine ⟨fun i => ⟨(h i).1,(mem_product.mp (mem_filter.mp (h i).2).1).1⟩,
      fun i => (mem_product.mp (mem_filter.mp (h i).2).1).2,?_⟩
    funext i
    exact congrArg Function.curry ((overlap _ _ _ _).mpr (mem_filter.mp (h i).2).2)

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq T] [DecidableEq H]
    [DecidableEq A] [DecidableEq J] [DecidableEq G] in
theorem raw_inj {x x' : Row I T H A J} {y y' : Hi I H A}
    (ht : ∀ i, tagAt b ids x i = tagAt b ids x' i) (he : raw b ids x y = raw b ids x' y') :
    (x,y) = (x',y') := by
  have hr (i : I) := sub_left_injective
    (show rowAt b ids x i = rowAt b ids x' i from congrArg Prod.fst (congrFun he i))
  have hs (i : I) := sub_left_injective
    (show srcAt b ids y i = srcAt b ids y' i from congrArg Prod.snd (congrFun he i))
  have htag (i : I) := sub_left_injective (ht i)
  apply Prod.ext
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact Prod.ext (Prod.mk.inj (hr i)).1 (Prod.mk.inj (Prod.mk.inj (hr i)).2).1
    · exact Prod.ext (htag i) (Prod.mk.inj (Prod.mk.inj (hr i)).2).2
  · exact funext fun i => neg_injective (hs i)

end Word3.Probe.Phys
