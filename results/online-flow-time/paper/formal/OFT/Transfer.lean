module

public import OFT.Lists

/-! Interpret a fixed public plan as actual chains. The realized
prefix is private. No policy chooses the interpretation. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory
open scoped Classical ENNReal

namespace Menu
variable {ι : Type} {M : Menu ι} {p : ι → ℝ} {slot : Bool}

def chain (hp : M.Has p) (i : ι) := (hp i).choose

theorem chain_spec (hp : M.Has p) (i : ι) :
    chain hp i <+: M.g i ∧ chain hp i ≠ [] ∧ p i = (chain hp i).sum := by
  obtain ⟨v,e,hn,hs⟩ := (hp i).choose_spec
  exact ⟨⟨v,e.symm⟩,hn,hs⟩

variable [Fintype ι]

def realize (h : M.Valid slot) (hp : M.Has p) : Input ι where
  r := M.r
  g := chain hp
  rn i := (h i).1
  pos i := (h i).2.1.prefix (chain_spec hp i).1
  ne i := (chain_spec hp i).2.1
  name := defaultNames ι
  table := M.g
  estimate i := (M.g i).head (h i).2.2.1

theorem realize_plan (h : M.Valid slot) (hp : M.Has p) : (realize h hp).plan = M := rfl
theorem realize_listed (h : M.Valid slot) (hp : M.Has p) : (realize h hp).Listed slot :=
  ⟨h,fun i => (chain_spec hp i).1⟩
theorem realize_p (h : M.Valid slot) (hp : M.Has p) : (realize h hp).p = p :=
  funext fun i => (chain_spec hp i).2.2.symm

variable {C : ℝ} {K : Problem}

def testRun (h : M.Valid slot) (P : Policy) (p : ι → ℝ) : Run ι :=
  if hp : M.Has p then P.run (realize h hp) else ⟨fun _ _ => 0,fun _ => 0⟩

theorem test_eq (h : M.Valid slot) (P : Policy) (hp : M.Has p) :
    testRun h P p = P.run (realize h hp) := by rw [testRun,dite_eq_left hp]

/-- This premise expresses only information simulation, never a
competitive guarantee, and is proved for each of the three models. -/
def Interprets (K : Problem) (h : M.Valid K.slot) :=
  (∀ p (hp : M.Has p), K.accepts (realize h hp)) ∧
  ∀ P, Admissible K P → ∀ p q (hp : M.Has p) (hq : M.Has q),
    Feasible M.r p (P.run (realize h hp)) → Feasible M.r q (P.run (realize h hq)) →
    ∀ t, BlindUntil (P.run (realize h hp)) (P.run (realize h hq)) t

universe u
theorem refutes (Z : Randomized.{u} K) (hc : 0 ≤ C) (h : M.Valid K.slot)
    (hd : M.Hard.{u} K.slot C) (he : Interprets K h) :
    ¬ Z.worst ≤ ENNReal.ofReal C := by
  intro hz
  let A := fun p w => testRun h (Z.alg w) p
  have good (p) (hp : M.Has p) :
      (∀ᵐ w ∂Z.ν, Legal K.slot M.r p (A p w)) ∧
      Integrable (fun w => (A p w).flow M.r) Z.ν ∧
      (∫ w, (A p w).flow M.r ∂Z.ν) ≤ C*opt M.r p := by
    have h' := Randomized.finite hz hc _ (he.1 _ hp)
    rw [realize_p] at h'
    simp only [A,test_eq _ _ hp]
    exact h'
  have hblind (p q) (hp : M.Has p) (hq : M.Has q) :
      ∀ᵐ w ∂Z.ν, ∀ t, BlindUntil (A p w) (A q w) t := by
    filter_upwards [(good p hp).1,(good q hq).1] with w hw hw'
    simp only [A,test_eq _ _ hp,test_eq _ _ hq] at hw hw' ⊢
    exact he.2 _ (Z.valid w) p q hp hq hw.1 hw'.1
  obtain ⟨p,hp,B,hb,hh⟩ := hd Z.ν A (fun p hp => (good p hp).1.mono fun _ h' => h'.1)
    hblind (fun p hp => (good p hp).2.1)
  exact hh.not_ge ((good p hp).2.2.trans (mul_le_mul_of_nonneg_left (opt_le hb.1) hc))

theorem lists_interpret {F : MenuClass} (early : Bool) (h : M.Valid slot) (hf : F M) :
    Interprets (lists slot early F) h := by
  refine ⟨fun _ hp => ⟨realize_listed h hp,hf⟩,?_⟩
  intro P hP p q hp hq _ _ t v _ he i
  exact hP.online _ _ ⟨realize_listed h hp,hf⟩ ⟨realize_listed h hq,hf⟩ v
    (aligned_lists (I:=realize h hp) (J:=realize h hq) rfl early (fun _ _ => ⟨rfl,rfl⟩) he) i i rfl

end Menu

end OFT
