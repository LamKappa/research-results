import RealT4.DetTables

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Ordered RealT4.Scale

variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid}
  {cs : I → Block} {k : I → ℕ} {x : I → Instance}

def Device.stable (v : Device C g) (cap : ∀ i, Board.area (g i) < 2^C.level i)
    (f : Eval C cs) (p : ∀ i, OrderedGrid (g i))
    (b : Budget C (fun i => (cs i).length*(2*Board.blocks (g i)+1)))
    (pairSize : Budget C (fun i => (double (g i)).length))
    (h : ∀ i, (Board.deltas (g i)).length ≤ words (C.level i) 3) :
    Eval C (fun i => Det.allResults (C.level i) (g i) (cs i)) := by
  let a := v.deltas.ascend v.deltaCost v.room 3 h
  let u := v.directories h
  let idx := u.arms.ascend u.armCost u.room 8 (fun i => Det.scales_bound _ _ (h i))
  let E := idx.also
  let full := u.addArms (fun i => Det.scales_bound _ _ (h i)) ⟨pairSize.k,pairSize.le⟩
  let targets := f.reuse (D:=E) id E.use.left.left (fun _ => rfl) (fun _ => le_rfl)
  let res := full.reports cap targets p ⟨b.k,b.le⟩
  exact a.extend (idx.extend res.eval)

def Public.fastDet (p : Public C k x) (z : Eval C.unit (fun _ => (0:ℝ)))
    (ne : ∀ i, Board.empty (x i)=false)
    (positive : ∀ i, 0 < unitScale (x i))
    (hb : ∀ i, rateD (k i) ≤ C.vol i) :
    Eval C (fun i => Det.allResults (height (k i)) (Det.grid (k i) (x i)) (Board.C (x i))) := by
  let g := fun i => Det.grid (k i) (x i)
  let m := p.pow 4 (by decide)
  let d := p.pow 2 (by decide)
  let prep := p.prepare m d (Eval.free (C:=C) z)
  let v : Eval C g := prep.change (fun i => by rw [p.shape];rfl)
  let D := v.also
  let w := p.pull D id (fun _ => rfl) (fun _ => rfl) D.unit.use.left
  have dim : ∀ i, D.level i=height (k i) := p.shape
  let diam : Tiny D (fun i => height (k i)) :=
    (Tiny.level D).down (fun i => (dim i).symm.le)
  have pair : Budget D (fun i => (double (g i)).length) :=
    (Budget.base D).down (fun i => by
      rw [double_len]
      exact (rate_d2 (k i)).trans_le (hb i))
  have cmp : Budget D (fun i => blocks (g i)*side (g i)*side (g i)) := by
    apply pair.down
    intro i;rw [double_len]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (cub_pos (k i)))
  let view : View D g := ⟨D.unit.use.right,diam,diam⟩
  let dev : Device D g :=
    ⟨view,positive,fun _ => sides_pos _,fun _ => cub_pos _,w.room,cmp⟩
  have ha : ∀ i, Board.area (g i)<2^D.level i := fun i => by
    rw [dim];exact Det.bounded _ _
  have ord : ∀ i, OrderedGrid (g i) :=
    fun i => (Det.well_grid (p.valid i) (ne i)).toOrderedGrid
  have ht : Budget D (fun i => (Board.C (x i)).length*(2*blocks (g i)+1)) := by
    apply Budget.triple
    intro i
    change (Board.C (x i)).length*(2*sides (k i)+1) ≤ 3*C.vol i
    apply le_trans (Nat.mul_le_mul_right _ (p.valid i).2.2.1)
    have h₀ := hb i
    have h₁ := size_d (k i)
    have h₂ := rate_d (k i)
    nlinarith
  have hs : ∀ i, (Board.deltas (g i)).length ≤ words (D.level i) 3 :=
    fun i => by rw [dim];exact Det.bound_deltas _ _
  let out := dev.stable ha w.read.right.right ord ht pair hs
  exact v.extend (out.change (fun i => by rw [dim];rfl))

def Public.deterministic (p : Public C k x) (b : ∀ i, rateD (k i) ≤ C.vol i) :
    Batch C (fun i => Det.runOn (k i) (x i)) := by
  let ans := fun i => Det.allResults (height (k i)) (Det.grid (k i) (x i)) (Board.C (x i))
  refine ⟨p.dispatch ans ?_,Budget.triple _ ?_⟩
  · intro J Y inst D r e hv env q z live pos
    exact q.fastDet z live pos (fun j => by rw [hv];exact b _)
  · intro i
    exact (Det.output_size (p.valid i)).trans (Nat.mul_le_mul_left _ (b i))

end RealT4.Circuit
