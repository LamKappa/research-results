import MinPlus.Endpoint

/-! The implementation materializes both input arrays once and closes over
    their common scale. No inner access traverses an input list. -/
namespace MinPlus.Wire
noncomputable section

def fetch (T : ℕ) (v : Array ℤ) (i : ℕ) : ℕ :=
  if h : i < v.size then (4*(T : ℤ)-v[i]).toNat else 0

theorem fetch_eq (T : ℕ) (A : List ℤ) : fetch T A.toArray = Signed.word T A := by
  funext i
  simp [fetch,Signed.word]

def cached (A D : List ℤ) : Frame :=
  let L := size A D
  let d := depth L
  let m := Signed.m A D
  let N := pad L
  let x := A.toArray
  let y := D.toArray
  let T := 2^m
  ⟨d,m+2*d+5,fetch T x,fun q => if q<N then 0 else fetch T y (q-N)⟩

theorem cached_eq (A D : List ℤ) : cached A D = frame A D := by
  simp only [cached,fetch_eq]
  rfl

def emit (f : Frame) (T k : ℕ) (P : Frame.Anchors) (C : Table ℤ) : Signed.Out :=
  let a := fun g => g*f.b+rd P (k*f.b+g)
  let v := fun g => f.X (a g)+f.Y (k+f.N-a g)
  let g := Diag.winner f.b v
  let i := a g
  let s := v g
  let count := Diag.gather f.b v (fun h => rd C (k*f.b+h)) s
  ⟨8*(T : ℤ)-s, i, k-i, count.toNat⟩

def machine (a b : List Word) : Run (List Row) :=
  let A := a.map read
  let D := b.map read
  let f := cached A D
  let T := Signed.T A D
  let p := f.loop f.w f.zeroes
  let c := f.batch 0 f.d p.val (f.fill 0 0) f.zeroes
  let z := (List.range (Signed.slots A D)).map (fun k => emit f T k p.val c.val)
  ⟨z.map (put f.w), p.cost+c.cost+16*f.scan + io (a.length+b.length) (B a b)⟩

theorem machine_eq (a b : List Word) : machine a b = execute a b := by
  simp only [machine,cached_eq]
  rfl

theorem verified (a b : List Word) :
    Signed.Solved (a.map read) (b.map read) ((machine a b).val.map unpack) ∧
    (machine a b).cost ≤ limit (a.length+b.length) (B a b) := by
  rw [machine_eq]
  exact binary a b

end
end MinPlus.Wire
