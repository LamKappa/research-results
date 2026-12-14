import RealT4.Pricing

noncomputable section
namespace RealT4.Circuit
open RealT4.Board RealT4.Machine RealT4.Scale RealT4.Probability

variable {I X : Type} [Fmt X] {C : Context I X} {k : I → ℕ} {x : I → Instance}
  {s : I → Random.Tape}

def Budget.triple {a : I → ℕ} (C : Context I X) (h : ∀ i, a i ≤ 3*C.vol i) :
    Budget C a :=
  ((Budget.base C).times (Budget.const C.unit 3)).down
    (fun i => (h i).trans_eq (Nat.mul_comm _ _))

def Public.randomPay (p : Public C k x) (hb : ∀ i, Random.budget (k i) (x i) (s i) ≤ C.vol i) :
    Pay C (fun i => Random.grid (k i) (x i)) (fun i => Board.C (x i)) s
      (fun i => rateR (k i)) := by
  let base := fun i => rateR (k i)
  let D := C.rebill base
  refine ⟨⟨2,fun i => by rw [p.shape];exact rateR_short _⟩,?_,?_,
     fun i => (Random.floor _ _ _).trans (hb i),?_⟩
  · exact (Budget.base D).down (fun i => by
      change rad (k i)*rad (k i)*rad (k i) ≤ rateR (k i)
      rw [rad_square,rate_r])
  · apply Budget.triple
    intro i
    change (Board.C (x i)).length*(2*rad (k i)+1) ≤ 3*rateR (k i)
    have he := (p.valid i).2.2.1
    have hf := size_r (k i)
    have hs := rate_r (k i)
    apply le_trans (Nat.mul_le_mul_right _ he)
    nlinarith
  · refine (Budget.base C).down ?_
    intro i
    rw [p.shape]
    apply le_trans _ (hb i)
    unfold Random.budget Random.tasks
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

def Public.fastRandom (p : Public C k x) (z : Eval C.unit (fun _ => (0:ℝ)))
    (ne : ∀ i, Board.empty (x i)=false)
    (positive : ∀ i, 0 < unitScale (x i))
    (t : Eval C.unit s) (hs : ∀ i, s i ∈ tapes (C.level i) (Random.rounds (C.level i)))
    (hb : ∀ i, Random.budget (k i) (x i) (s i) ≤ C.vol i) :
    Eval C (fun i => Random.results (height (k i)) (Random.grid (k i) (x i)) (Board.C (x i)) (s i)) := by
  let g := fun i => Random.grid (k i) (x i)
  let a := p.pow 3 (by decide)
  let prep := p.prepare a a (Eval.free (C:=C) z)
  let v : Eval C g := prep.change (fun i => by rw [p.shape];rfl)
  let D := v.also
  let w := p.pull D id (fun _ => rfl) (fun _ => rfl) D.unit.use.left
  let cost := p.randomPay hb
  let bound := fun i => (Random.floor (k i) (x i) (s i)).trans (hb i)
  have dim : ∀ i, D.level i=height (k i) := p.shape
  let diam : Tiny D (fun i => height (k i)) :=
    (Tiny.level D).down (fun i => (dim i).symm.le)
  have cmp : Budget D (fun i => blocks (g i)*side (g i)*side (g i)) :=
    (Budget.base D).down (fun i => by
      change rad (k i)*rad (k i)*rad (k i) ≤ C.vol i
      rw [rad_square,rate_r];exact bound _)
  let view : View D g := ⟨D.unit.use.right,diam,diam⟩
  let dev : Device D g :=
    ⟨view,positive,fun i => rad_pos _,fun i => rad_pos _,w.room,cmp⟩
  have ha : ∀ i, Board.area (g i)<2^D.level i := fun i => by
    rw [dim];exact Random.area_lt _ _
  have ord : ∀ i, OrderedGrid (g i) :=
    fun i => (Random.well_grid (p.valid i) (ne i)).toOrderedGrid
  let t' := Eval.unitUse (C:=C) t D id (fun _ => rfl) D.use.left
  let r := dev.random ha w.read.right.right ord t' hs (cost.next v)
  exact v.extend (r.eval.change (fun i => by rw [dim];rfl))

/-- Handles empty lists and zero inputs in the same program as the main case. -/
def Public.random (p : Public C k x) (t : Eval C.unit s)
    (hs : ∀ i, s i ∈ tapes (C.level i) (Random.rounds (C.level i)))
    (hb : ∀ i, Random.budget (k i) (x i) (s i) ≤ C.vol i) :
    Batch C (fun i => Random.runOn (k i) (x i) (s i)) := by
  let ans := fun i => Random.results (height (k i)) (Random.grid (k i) (x i))
      (Board.C (x i)) (s i)
  refine ⟨p.dispatch ans ?_,Budget.triple _ ?_⟩
  · intro J Y inst D r e hv env q z live pos
    let seed := Eval.unitUse (C:=C) t D.unit r e env
    exact q.fastRandom z live pos seed
      (fun j => by rw [e];exact hs (r j)) (fun j => by rw [hv];exact hb (r j))
  · intro i
    exact (Random.output_size (p.valid i) _).trans
      (Nat.mul_le_mul_left _ ((Random.floor _ _ _).trans (hb i)))

end RealT4.Circuit
