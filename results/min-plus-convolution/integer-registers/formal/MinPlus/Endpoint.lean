import MinPlus.Binary
namespace MinPlus.Wire
open RealT4
noncomputable section

def volume (l : ℕ) := pad l * side l
def io (l w : ℕ) := 10000*(l+1)*w^2
def execute (a b : List Word) : Run (List Row) :=
  let A := a.map read
  let D := b.map read
  let r := program A D
  ⟨r.val.map (put (frame A D).w), r.cost + io (a.length+b.length) (B a b)⟩

def limit (l z : ℕ) :=
  let n := volume l
  let u := (z+2)*3
  let s := n*(10000*(AP.wordBits u)^2)
  let c := 10^11*n*slack (4*n)^5*(u+1)^4 + 8*s
  z*(4*c+13*s+z*(c+3*s))+c+17*s + io l z

theorem volume_sq (l : ℕ) : volume l ^ 2 ≤ 64*(l+1)^3 := by
  calc
    volume l ^ 2 = pad l ^ 3 := by unfold volume pad; ring
    _ ≤ (4*(l+1))^3 := Nat.pow_le_pow_left (sizes l).2 _
    _ = _ := by ring

theorem widths (a b : List Word) :
    let f := frame (a.map read) (b.map read)
    f.d ≤ B a b ∧ f.w ≤ B a b ∧ f.n = volume (a.length+b.length) := by
  simp only [frame,size,Frame.n,Frame.N,Frame.b,List.length_map,volume,pad,side,
    B,digits,depth,Signed.m]
  have h1 := read_bound a
  have h2 := read_bound b
  exact ⟨by omega,by omega,True.intro⟩

theorem allowance (a b : List Word) :
    let f := frame (a.map read) (b.map read)
    bound f + io (a.length+b.length) (B a b) ≤ limit (a.length+b.length) (B a b) := by
  intro f
  let z := B a b
  let v := (z+2)*3
  let s := f.n*(10000*(AP.wordBits v)^2)
  let c := 10^11*f.n*slack (4*f.n)^5*(v+1)^4 + 8*s
  obtain ⟨hd,hw,hn⟩ := widths a b
  change f.d ≤ z at hd
  change f.w ≤ z at hw
  change f.n = _ at hn
  have hu : f.u ≤ v := by unfold Frame.u; unfold v; omega
  have he : AP.wordBits f.u ≤ AP.wordBits v := by unfold AP.wordBits; omega
  have hs : f.scan ≤ s :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))
  have hc : f.budget ≤ c :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hu) _))
      (Nat.mul_le_mul_left _ hs)
  have hr : f.roundPrice ≤ 4*c+13*s+z*(c+3*s) :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ hs))
      (Nat.mul_le_mul hd (Nat.add_le_add hc (Nat.mul_le_mul_left _ hs)))
  unfold limit
  rw [← hn]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hw hr) hc)
    (Nat.mul_le_mul_left _ hs)) (Nat.le_refl _)

/-- No promise on lengths, signs, padding, ties or input order. -/
theorem binary (a b : List Word) :
    Signed.Solved (a.map read) (b.map read) ((execute a b).val.map unpack) ∧
    (execute a b).cost ≤ limit (a.length+b.length) (B a b) := by
  obtain ⟨hs,hc⟩ := end_to_end (a.map read) (b.map read)
  constructor
  · let A := a.map read
    let D := b.map read
    have eq : (execute a b).val.map unpack = (program A D).val := by
      simp only [execute,List.map_map]
      conv => rhs; rw [← List.map_id (program A D).val]
      apply List.map_congr_left
      intro o ho
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ho
      exact unput (hs.2 i hi)
    rw [eq]; exact hs
  · exact (Nat.add_le_add_right hc _).trans (allowance a b)

end
end MinPlus.Wire
