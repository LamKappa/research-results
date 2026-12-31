import BOne.OuterBounds

/-! One word coefficient chosen after compilation and before n.
The startup literal, the input and work span, and all intermediate
values use this very same coefficient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
namespace Outer
variable (A : Child κ w) (short : Bool)

structure Allowed (x : V κ w) (c : Code) (u d : ℕ) : Prop where
  program : c.size ≤ limit x.n d
  line : inputWords x.n ≤ limit x.n d
  cells : space A x ≤ limit x.n d
  size : (x.n+x.K+2)^u ≤ limit x.n d
  tape : Ram.Fits (limit x.n d) (sourceLine short x.n x.a)

theorem input_short {n : ℕ} {d : ℕ} (a : 10 ≤ d) :
    inputWords n ≤ limit n d := by
  have u : 5 ≤ (n+2)^9 := by
    apply le_trans (by decide : 5 ≤ (2:ℕ)^9)
    exact Nat.pow_le_pow_left (Nat.le_add_left 2 n) _
  have h : inputWords n ≤ (n+2)^(9+1) := by
    rw [pow_succ]
    exact (show inputWords n ≤ 5*(n+2) by unfold inputWords;omega).trans
      (Nat.mul_le_mul_right _ u)
  exact h.trans (raised (size_two _) a)

theorem choose (K u : ℕ) (c : Code) :
    ∃ d, 0 < d ∧ ∀ x : V κ w, x.K=K → Allowed A short x c u d := by
  obtain ⟨a,ha⟩ := word_limit A K
  have r : Bound id (fun n : ℕ => n+2) := ⟨1,by simp⟩
  obtain ⟨v,hv⟩ := (r.add (Bound.const id K)).pow u
  let d := 10 + a + v + c.size + κ + w
  refine ⟨d,by unfold d;omega,?_⟩
  intro x eq
  have lift {i : ℕ} (h : i ≤ d) : (x.n+2)^i ≤ limit x.n d :=
    raised (size_two _) h
  refine ⟨(fixed (size_two _) _).trans (lift (by unfold d;omega)),input_short (by unfold d;omega),
    (ha x eq).trans (lift (by unfold d;omega)),?_,?_⟩
  · rw [eq,show x.n+K+2=x.n+2+K by omega]
    exact (hv x.n).trans (lift (by unfold d;omega))
  · refine source_limit short x.ok ?_ (lift (by unfold d;omega)) ?_
    · exact (Nat.pow_le_pow_left (Nat.le_add_right x.n 2) κ).trans (lift (by unfold d;omega))
    · exact (show x.n ≤ (x.n+2)^1 by simp).trans (lift (by unfold d;omega))

theorem size_both (x : V κ w) :
    x.K < space A x ∧ 4*x.a.len ≤ space A x := by
  unfold space dest count
  omega

def machine (K : ℕ) (c : Code) := Code.seq (.atom (.const 0 (K:ℤ))) c
def device (x : V κ w) (d : ℕ) : Device :=
  ⟨sourceLine short x.n x.a,sourceSize short x.n,space A x,limit x.n d⟩

theorem init {K u d : ℕ} {x : V κ w} {c : Code} (eq : x.K=K)
    (h : Allowed A short x (machine K c) u d) :
    let D := device A short x d
    let m := Ram.set Word3.zero 0 (K:ℤ)
    Run D.input D.length D.words D.limit (.atom (.const 0 (K:ℤ))) Word3.zero m 16 ∧
    Init (ctx A short) x D m K u := by
  intro D m
  have first := (size_both A x).1
  have start : Run D.input D.length D.words D.limit (.atom (.const 0 (K:ℤ))) Word3.zero m 16 :=
    .atom (show 0 < space A x by omega)
      (by change (K:ℤ).natAbs ≤ limit x.n d;rw [Int.natAbs_natCast,←eq];exact first.le.trans h.cells)
  exact ⟨start,⟨⟨rfl,rfl,le_rfl,by rw [eq];exact set_same ..⟩,eq.ge,first.le,h.cells,h.size,
    start.safe fun _ => Nat.zero_le _⟩⟩

end Outer
end BOne.Single
