import RealT4.Expected

noncomputable section
namespace RealT4.Circuit
open RealT4.Board RealT4.Machine RealT4.Random

variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid} {ts : I → List Job}

def Eval.replace {t : I → Job} {p q : I → Pt} (f : Eval C t) (x : Eval C p) (y : Eval C q) :
    Eval C (fun i => Random.replace (t i) (p i) (q i)) :=
  f.left.both (f.right.left.both (x.both y))

def View.pivot {t : I → Job} {p : I → Pt} (a : View C g) (f : Eval C t) (x : Eval C p) :
    Eval C (fun i => Random.pivot (g i) (t i) (p i)) := by
  let y := a.value f.right.left x
  let c := f.left.left
  let high := f.replace x f.right.right.right
  let low := f.replace f.right.right.left x
  let done := f.replace x x
  exact ((y.less c).branch high ((c.less y).branch low done)).change
    (fun _ => by simp [Random.pivot])

def Eval.bits {p : I → ℕ} (x : Eval C p) : Eval C (fun i => RealT4.bits (p i)) :=
  x.log.add (C.const 1)

theorem bits_short {p h : ℕ} (hp : p < 2^h) (hh : 0 < h) : bits p ≤ h := by
  by_cases hz : p=0
  · have := Nat.log2_le_self p; unfold bits;omega
  · exact (Nat.log2_lt hz).mpr hp

def Eval.modulus {p : I → ℕ} (x : Eval C p)
    (hp : ∀ i, p i < 2^C.level i) (hh : ∀ i, 0 < C.level i) :
    Eval C (fun i => Random.modulus (p i)) := by
  let b := fun i => bits_short (hp i) (hh i)
  exact x.bits.pow2 ((Tiny.level C).down b)
    ⟨1,fun i => Nat.pow_le_pow_right (by decide)
      (show RealT4.bits (p i) ≤ (C.level i+1)*1 by have := b i;omega)⟩

def Index.areaExtent (v : Index C g) (cap : ∀ i, Board.area (g i) < 2^C.level i) :
    Extent C (fun i => Board.area (g i)) where
  count := v.api.left.right.mul v.api.left.right
  width := ⟨C.level,C.unit.h,Tiny.level C,⟨1,fun _ =>
    Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_one];omega)⟩⟩
  lt := cap

theorem Device.positive_level (v : Device C g) (cap : ∀ i, Board.area (g i) < 2^C.level i) (i : I) :
    0 < C.level i := by
  have hi := cap i
  have ht : 0 < Board.area (g i) := Nat.mul_pos (v.dp i) (v.dp i)
  by_contra he
  rw [show C.level i=0 by omega,pow_zero] at hi
  omega

def scored (g : Grid) (z : ℕ) (t : Job) := (t,Random.rank g t z, mass g t)
abbrev Scored := Job × ℕ × ℕ

def Index.score {z : I → ℕ} (v : Index C g) (cap : ∀ i, Board.area (g i)<2^C.level i)
    (f : Batch C ts) (seed : Eval C.unit z) (ok : ∀ i, ∀ t ∈ ts i, legal (g i) t) :
    Batch C (fun i => (ts i).map (scored (g i) (z i))) := by
  let size := v.mass f (fun _ t => t.2) f.eval.items.use.right.right ok
  let massAt := fun i => Random.mass (g i)
  let joined := f.attach massAt size (C.const 0)
  let D := joined.eval.items
  let t := D.use.right
  have hp : ∀ p : Items (fun i => (ts i).map (fun q => (q,massAt i q))),
      p.val.2.2 < 2^D.level p := by
    rintro ⟨⟨i,y⟩,hy⟩
    change y ∈ (ts i).map (fun q => (q,massAt i q)) at hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    exact (window_size _ _).trans_lt (cap i)
  let r := (Eval.localAt (C:=C) seed joined).mod
    (t.right.modulus hp (fun j => v.positive_level cap j.val.1))
  let out := joined.map (fun i x => (x.1,z i%Random.modulus x.2,x.2))
    (t.left.both (r.both t.right))
  exact out.change (fun _ => by rw [List.map_map];rfl)

def Index.round {z : I → ℕ} (v : Index C g) (cap : ∀ i, Board.area (g i)<2^C.level i)
    (f : Batch C ts) (seed : Eval C.unit z) (ok : ∀ i, ∀ t ∈ ts i, legal (g i) t) :
    Batch C (fun i => Random.round (C.level i) (g i) (z i) (ts i)) := by
  let s := v.areaExtent cap
  let sc := v.score cap f seed ok
  let tag := fun (_ : I) (a : Scored) => (a.1.2,a.2.1)
  let a := sc.eval.items.use.right
  have valid : ∀ i, ∀ y ∈ (ts i).map (scored (g i) (z i)), Board.good (g i) (tag i y).1 := by
    intro i y hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact ok i b hb
  let picks := v.pickMap s sc tag (a.left.right.both a.right.left) valid
  let p := fun i (x : Scored) => Board.pick (C.level i) (g i) x.1.2 x.2.1
  let both := sc.attach p picks (View.pointZero C)
  let u := both.eval.items.use.right
  let dev := v.toView.localAt both
  let test := u.left.right.left.lt u.left.right.right
  let applyPivot := dev.pivot u.left.left u.right
  let ans := both.map (fun i x => if x.1.2.1 < x.1.2.2 then Random.pivot (g i) x.1.1 x.2 else x.1.1)
    ((test.branch applyPivot u.left.left).change (fun _ => by simp;rfl))
  exact ans.change (fun _ => by rw [List.map_map,List.map_map];rfl)

end RealT4.Circuit
