import RealT4.ArmCompiler

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Ordered RealT4.Det
variable {I X A B Q : Type} [Fmt X] [Fmt A] [Fmt B] [Fmt Q] {C : Context I X}
  {g : I → Grid}

def oneCut (w : Width C) (x : Field C A ℕ) (y : Field C B ℕ) (Q : Type) [Fmt Q] :
    Form w.turn A B Q :=
  Form.atomic (onLevel w (cutRole w x true false)) (onLevel w (cutRole w y true true))
    (oneEdge w.turn Q)

theorem cut_value (w : Width C) (x : Field C A ℕ) (y : Field C B ℕ)
    (p : Turns w.n) (a : A) (b : B) (q : Q) :
    (oneCut w x y Q).value p a b q =
     indicator (Sep.cut (x.val p.val.1 a) (y.val p.val.1 b) p.val.2) := by
  rw [oneCut,Form.atomic_val]
  simp only [hit,contribution,ask,onLevel,cutRole,placeKey,ite_true,oneEdge,Field.shared,
    bitWeight,indicator,Sep.cut,Bool.false_eq_true,ite_false]
  split_ifs <;> grind

def Dual.cache (v : Dual C g) :
    Catalog v.delta.width.turn (fun p => Det.arms (g p.val.1) (v.delta.ref p.val.1)) :=
  let D := v.delta.width.turn
  v.catalog.pull D (fun p => p.val.1) (fun _ => rfl) D.unit.use.left

def Dual.clause (v : Dual C g) (x : Field C A ℝ) (y : Field C B ℝ) (t : Field C Q ℝ) :
    Form v.delta.width.turn A B Q :=
  let w := v.delta.width
  let s := v.cache
  let cut := oneCut w (v.delta.keyField x) (v.delta.keyField y) Q
  let lim := s.ceilField (raised w t)
  let left := Form.ltAQ s.width (s.keyField (v.delta.localArm x)) B lim
  let right := Form.ltBQ s.width A (s.keyField (v.delta.localArm y)) lim
  (cut.times left).times right

theorem Dual.clause_val (v : Dual C g) (x : Field C A ℝ) (y : Field C B ℝ)
    (t : Field C Q ℝ) (p : Turns v.delta.width.n) (a : A) (b : B) (q : Q)
    (hx : occurs (deltas (g p.val.1)) (x.val p.val.1 a))
    (hy : occurs (deltas (g p.val.1)) (y.val p.val.1 b)) :
    (v.clause x y t).value p a b q =
     indicator (Sep.cut (v.delta.code p.val.1 (x.val p.val.1 a))
       (v.delta.code p.val.1 (y.val p.val.1 b)) p.val.2 ∧
       max (arm (v.delta.ref p.val.1) (x.val p.val.1 a) p.val.2)
           (arm (v.delta.ref p.val.1) (y.val p.val.1 b) p.val.2) ≤ t.val p.val.1 q) := by
  let l := v.delta.localArm x
  let r := v.delta.localArm y
  let threshold := raised v.delta.width t
  let s := v.cache
  have h₀ := s.ceil_lt p (threshold.val p q)
  have he : s.code p (l.val p a) < s.ceiling p (threshold.val p q) ↔
      l.val p a ≤ threshold.val p q :=
    s.atMost p (arm_mem _ hx p.property)
  have hf : s.code p (r.val p b) < s.ceiling p (threshold.val p q) ↔
      r.val p b ≤ threshold.val p q :=
    s.atMost p (arm_mem _ hy p.property)
  rw [clause,Form.times_val,Form.times_val,cut_value,
      Form.ltAQ_val _ _ _ _ _ _ _ h₀,Form.ltBQ_val _ _ _ _ _ _ _ h₀]
  change indicator (Sep.cut (v.delta.code p.val.1 (x.val p.val.1 a))
       (v.delta.code p.val.1 (y.val p.val.1 b)) p.val.2) *
       (if s.code p (l.val p a) < s.ceiling p (threshold.val p q) then 1 else 0) *
       (if s.code p (r.val p b) < s.ceiling p (threshold.val p q) then 1 else 0) =
       indicator (_ ∧ max (l.val p a) (r.val p b) ≤ threshold.val p q)
  have aux : ∀ (P U V : Prop) [Decidable P] [Decidable U] [Decidable V],
      indicator P * (if U then 1 else 0) * (if V then 1 else 0) =
        indicator (P ∧ U ∧ V) := by
    intros; unfold indicator;split_ifs <;> grind
  rw [aux]
  unfold indicator
  simp only [he,hf,max_le_iff]

def Dual.direct (v : Dual C g) (x : Field C A ℝ) (y : Field C B ℝ) (t : Field C Q ℝ) :
    Form C A B Q :=
  let w := v.catalog.width
  Form.stack v.delta.width (fun i => 1*w.n i*w.n i)
    (((C.unit.const 1).mul w.get).mul w.get)
    (((Budget.const C.unit 1).times w.small).times w.small)
    (v.clause x y t) (fun _ => rfl)

theorem Dual.direct_val (v : Dual C g) (x : Field C A ℝ) (y : Field C B ℝ)
    (t : Field C Q ℝ) (i : I) (a : A) (b : B) (q : Q)
    (hx : occurs (deltas (g i)) (x.val i a)) (hy : occurs (deltas (g i)) (y.val i b)) :
    (v.direct x y t).value i a b q =
    ∑ j ∈ Finset.range (v.delta.width.n i), indicator
      (Sep.cut (v.delta.code i (x.val i a)) (v.delta.code i (y.val i b)) j ∧
       max (arm (v.delta.ref i) (x.val i a) j)
           (arm (v.delta.ref i) (y.val i b) j) ≤ t.val i q) := by
  apply Form.stack_val
  intro j hj
  exact v.clause_val x y t ⟨(i,j),hj⟩ a b q hx hy

end RealT4.Circuit
