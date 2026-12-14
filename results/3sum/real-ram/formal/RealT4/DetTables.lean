import RealT4.DetProgram

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered RealT4.Circuit RealT4.Scale

def bake (h : ℕ) (xs : Block) : Axis := vec h (sorted h xs)
def differences (h : ℕ) (g : Grid) := bake (addr h 3) (deltas g)
def scaleList (h : ℕ) (g : Grid) := arms g (differences h g)
def scales (h : ℕ) (g : Grid) := bake (addr h 8) (scaleList h g)

theorem bake_ok (h : ℕ) (xs : Block) (hl : xs.length < 2^h) :
    Book xs (bake h xs) :=
  ⟨sorted h xs,rfl,stage_perm _ _,sorted_ok hl.le,(stage_perm _ _).length_eq.trans_lt hl⟩

theorem depth_bound (h : ℕ) : addr h 3 ≤ words h 4 := by
  have he : 6 ≤ words h 3 := le_trans (by decide : 6 ≤ (2:ℕ)^3)
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  exact le_trans (show addr h 3 ≤ (h+1)*6 by unfold addr;omega) (w_mul (h_word h) he)

theorem scales_bound (h : ℕ) (g : Grid) (he : (deltas g).length ≤ words h 3) :
    (scaleList h g).length ≤ words h 8 := by
  have h₁ := w_mul he (depth_bound h)
  have h₂ := w_sum h₁ (le_refl (words h 0))
  rw [words_zero] at h₂
  simpa only [scaleList,arms,List.length_cons,List.length_map,List.length_product,
    List.length_range,differences,bake,vec] using h₂

theorem deltaBook (h : ℕ) (g : Grid) (he : (deltas g).length ≤ words h 3) :
    Book (deltas g) (differences h g) :=
  bake_ok _ _ ((he.trans (words_mono _ (Nat.le_add_right _ 2))).trans_lt (addr_spec h 3).full)
theorem scaleBook (h : ℕ) (g : Grid) (he : (deltas g).length ≤ words h 3) :
    Book (arms g (differences h g)) (scales h g) :=
  bake_ok _ _ (((scales_bound h g he).trans (words_mono _ (Nat.le_add_right _ 2))).trans_lt
    (addr_spec h 8).full)

def grid (k : ℕ) (x : Instance) :=
  prepare (height k) (sides k) (cub k) (unitScale x) x
def allResults (h : ℕ) (g : Grid) (cs : Block) :=
  reports h g (differences h g) (scales h g) cs

def runOn (k : ℕ) (x : Instance) :=
  guarded x (allResults (height k) (grid k x) (C x))

variable {k : ℕ} {x : Instance}

theorem bound_deltas (k : ℕ) (x : Instance) : (deltas (grid k x)).length ≤ words (height k) 3 := by
  simp only [deltas,List.length_append,List.length_map,rows_len]
  change sides k*cub k*cub k+sides k*cub k*cub k ≤ _
  have ht : cub k ≤ size k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [cub_product]
  have hb := w_mul (size_short k) (ht.trans (size_short k))
  exact (Nat.add_le_add hb hb).trans (words_double _ _)

theorem bounded (k : ℕ) (x : Instance) : area (grid k x)<2^height k :=
  (cub_side k).trans_le (sides_le k) |>.trans_lt (size_small k)

theorem well_grid (hx : Fits (size k) x) (he : Board.empty x=false) :
    Covers (grid k x) x :=
  covered (sides_pos _) (cub_pos _) (Board.nonempty he)
    (fun r => (hx.values r).1.trans (size_small k).le)
    (fun r => (hx.values r).1.trans_eq (cub_product _).symm)

theorem semantics (hx : Fits (size k) x) : Reports x (runOn k x) :=
  guarded_ok (fun he _ => result_spec (well_grid hx he)
    (deltaBook _ _ (bound_deltas _ _)) (scaleBook _ _ (bound_deltas _ _)) (bounded _ _))

theorem output_size (hx : Fits (size k) x) : (runOn k x).length ≤ 3*rateD k := by
  apply le_trans (guarded_length (a:=2*rateD k) (b:=size k) _ hx.2.2.1)
  · have := size_d k;omega
  · have h := Random.all_length (grid k x) (C x)
    rw [Random.jobs,List.length_map] at h
    rw [allResults,reports,List.length_map,h,←rate_d]
    change (C x).length*(2*sides k) ≤ _
    exact (Nat.mul_le_mul_right _ hx.2.2.1).trans_eq (by ring)

end RealT4.Det

namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Ordered

variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid} {source : I → Block}

def compileBook (f : Eval C source) (b : Budget C (fun i => (source i).length))
    (w : Short C C.vol) (k : ℕ) (h : ∀ i, (source i).length ≤ words (C.level i) k) :
    Catalog (f.ascend b w k h).also source := by
  let p := f.ascend b w k h
  have he : ∀ i, (source i).length < 2^addr (C.level i) k := fun i =>
    ((h i).trans (words_mono _ (Nat.le_add_right k 2))).trans_lt (addr_spec _ _).full
  exact ⟨Width.publicSize p.also k,fun i => sorted (addr (C.level i) k) (source i),
    fun i => sorted_ok (he i).le,fun _ => stage_perm _ _,
    fun i => (stage_perm _ _).length_eq.trans_lt (he i),p.also.unit.use.right⟩

def Device.directories (v : Device C g) (h : ∀ i, (Board.deltas (g i)).length ≤ words (C.level i) 3) :
    Index (v.deltas.ascend v.deltaCost v.room 3 h).also g := by
  let D := (v.deltas.ascend v.deltaCost v.room 3 h).also
  exact ⟨v.pull D id (fun _ => rfl) (fun _ => rfl) D.unit.use.left,
    compileBook v.deltas v.deltaCost v.room 3 h⟩

def Index.addArms (v : Index C g)
    (h : ∀ i, (Det.arms (g i) (v.delta.ref i)).length ≤ words (C.level i) 8)
    (b : Budget C (fun i => (double (g i)).length)) :
    Dual (v.arms.ascend v.armCost v.room 8 h).also g := by
  let D := (v.arms.ascend v.armCost v.room 8 h).also
  exact ⟨v.pull D id (fun _ => rfl) (fun _ => rfl) D.unit.use.left,
    compileBook v.arms v.armCost v.room 8 h,⟨b.k,b.le⟩⟩

end RealT4.Circuit
