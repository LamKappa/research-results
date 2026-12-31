import BOne.MapTape

/-! Local production of the dictionary header and all records.
Values may have either sign, and the length may be zero. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8500
namespace BOne.Dict
open Word3 Word3.Ram Word3.Trie BOne.Arrays
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N d S T : X → ℕ} {k : (x : X) → Fin (N x) → ℕ}
    {v : (x : X) → Fin (N x) → ℤ}

structure Input (C : Context X) (d : X → ℕ) {N : X → ℕ}
    (k : (x : X) → Fin (N x) → ℕ) (v : (x : X) → Fin (N x) → ℤ) : Prop where
  count : NatFast C N
  depth : Width C d
  keys : ReadEach C N k
  weights : Fill.Local C N v
  short : ∀ x i, k x i < 2^d x

theorem Input.pull (p : Input C d k v) (e : Embeds E C π) :
    Input E (d ∘ π) (N:=N ∘ π) (fun y => k (π y)) (fun y => v (π y)) :=
  ⟨e.nat p.count,p.depth.pull e,fun i => p.keys (e.chain i),
    fun i => p.weights (e.chain i),fun _ => p.short _⟩

theorem head_fast (n : NatFast C N) : NatFast C (fun x => head (N x)) :=
  (NatFast.const C 17).add ((NatFast.const C 2).mul n)

theorem size_fast (n : NatFast C N) (w : Width C d) : NatFast C (room N d) :=
  ((head_fast n).add ((NatFast.const C 3).mul (((NatFast.const C 1).add
    (n.mul w.read)).add (.const C 1)))).add (.const C 0)

theorem ctrl_read (n : NatFast C N) (w : NatFast C d) {i : X → ℕ} (r : NatFast C i) :
    Ram.Fast C (fun x => ctrl (N x) (d x) (i x)) := by
  have test (t : ℕ) : Tests C (fun x => i x=t) := r.eq (.const C t)
  exact Ram.Fast.ite (test 0) (head_fast n) (Ram.Fast.ite (test 6) n
    (Ram.Fast.ite (test 7) (.const _ 17) (Ram.Fast.ite (test 16) w (.const _ 0))))

theorem Input.read (p : Input C d k v) {i : X → ℕ} (a : NatFast C i)
    (hi : ∀ x, i x < head (N x)) :
    Ram.Fast C (fun x => word (d x) (k x) (v x) (i x)) := by
  let P := fun x => i x < 17
  refine Ram.Fast.cases (P:=P) (a.lt (.const C 17)) ?_ ?_
  · have e := C.enter P
    exact (e.value (ctrl_read p.count p.depth.read a)).change
      fun y => by simp only [word,ite_eq_left (show i y.val < 17 from y.property)]
  · have e := C.enter fun x => ¬P x
    let j := fun x : {x // ¬P x} => i x.1-17
    let t := fun x : {x // ¬P x} => (⟨j x/2,by
      have s : i x.1 < 17+2*N x.1 := hi _
      have u : ¬i x.1 < 17 := x.2
      unfold j;omega⟩ : Fin (N x.1))
    have g : NatFast _ j := e.nat (a.sub (.const _ 17))
    have b : NatFast _ (fun x => (t x).val) := g.div (.const _ 2)
    have q : Tests _ (fun x => j x%2=0) :=
      (g.mod (.const _ 2) (fun _ => by decide)).eq (.const _ 0)
    apply (Ram.Fast.ite q (p.keys e t b) (p.weights e t b)).change
    intro x
    have u : ¬i x.1 < 17 := x.2
    simp only [word,ite_eq_right u]
    have y : (i x.1-17)/2 < N x.1 := (t x).isLt
    simp only [pad,dite_eq_left y]
    rfl

theorem Input.header (p : Input C d k v) : Fill.Local C (fun x => head (N x)) (tape d k v) :=
  fun e j hj => (p.pull e).read hj (fun x => (j x).isLt)

end BOne.Dict
