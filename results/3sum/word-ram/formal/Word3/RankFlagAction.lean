import Word3.RankFlagLocate

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition
variable {p k s w ptr n x v : ℕ} [hp : Fact p.Prime] {J : Job p k}
variable {P : J.Final} {m : Store} {i : Fin J.total} {mark : Bool}

def fetch (mark : Bool) : Code :=
  .atom (if mark then .copy 2 0 else .load 2 0)

def flags (J : Job p k) := J.O+3*J.total

def whereAt (J : Job p k) (mark : Bool) (i x : ℕ) : ℕ :=
  if mark then J.flags+i else J.tmp+x

def counter (mark : Bool) (v : ℕ) := if mark then (if 1 < v then 1 else 0) else v+1

def adjust (k : ℕ) (mark : Bool) : List Instr :=
  [if mark then .bin 7 .lt 8 7 else .bin 7 .add 7 8,
   if mark then .bin 6 .add (header k+31) 2 else .copy 6 6,
   .bin 0 .add 0 8,.bin 1 .sub 1 8]

def useKey (k : ℕ) (mark : Bool) :=
  Code.seq (fetch mark) <| .seq (lookup k) <|
    .seq (block (adjust k mark)) (.atom (.store 6 7))

structure Iterator (ptr n : ℕ) (m : Store) : Prop where
  pos : m 0 = ptr
  left : m 1 = n
  one : m 8 = 1

omit hp in
theorem fetch_run (I : Store) (r : ℕ) (hs : s ≤ w) (h₀ : 22 ≤ s) (hi : i.val < s)
    (current : m 0 = ptr)
    (target : if mark then ptr = i.val else ptr < s ∧ m ptr = i.val) :
    ∃ u, Run I r s w (fetch mark) m u 16 ∧ u 2 = i.val ∧ ∀ j, j ≠ 2 → u j = m j := by
  have hw : (i.val : ℤ).natAbs ≤ w := read_nat (by omega)
  refine ⟨set m 2 i.val,?_,set_same _ _ _,fun _ hj => set_ne _ _ hj⟩
  cases mark with
  | false =>
    change ptr < s ∧ m ptr = i.val at target
    exact atom_value (i := .load 2 0) (z := i.val)
      (by simp only [Instr.access,current,Int.toNat_natCast];omega)
      (by rw [Instr.value,current,Int.toNat_natCast,target.2]) hw
  | true =>
    change ptr = i.val at target
    exact atom_value (i := .copy 2 0) (z := i.val) (by simp [Instr.access];omega)
      (by rw [Instr.value,current,target]) hw

theorem adjust_run (I : Store) (r : ℕ) (reg : J.Regions s w) (room : J.tmp+J.power ≤ s)
    (mark : Bool) (iter : Iterator ptr (n+1) m) (ht : ptr < s) (hn : n ≤ w)
    (h2 : m 2 = i.val) (h6 : m 6 = ↑(J.tmp+x)) (h7 : m 7 = v)
    (hflags : m (header k+31) = J.flags) (hx : x < J.power) (hv : v < w) :
    ∃ out, Run I r s w (block (adjust k mark)) m out 69 ∧ Iterator (ptr+1) n out ∧
      out 6 = ↑(J.whereAt mark i.val x) ∧ out 7 = ↑(counter mark v) ∧
      ∀ j, 22 ≤ j → out j = m j := by
  have ord := reg.order
  have he : J.flags+J.total = J.M := by unfold flags;have := reg.full;omega
  let vs : List ℤ := [↑(counter mark v),↑(J.whereAt mark i.val x),↑(ptr+1),↑n]
  have ok : Ready I r s w m (adjust k mark) vs := by
    cases mark
    · simp only [Ready,vs,adjust,counter,whereAt,Bool.false_eq_true,↓reduceIte,
        Instr.access,Instr.value,Instr.dest,Ram.set,Op.eval,Nat.reduceEqDiff,h6,h7,
        iter.pos,iter.left,iter.one,Int.natAbs_natCast,true_and,and_true]
      omega
    · simp only [Ready,vs,adjust,counter,whereAt,↓reduceIte,Instr.access,Instr.value,
        Instr.dest,Ram.set,Op.eval,show header k+31 ≠ 7 by omega,Nat.reduceEqDiff,hflags,h2,h7,
        iter.pos,iter.left,iter.one,Int.natAbs_natCast,and_true]
      split_ifs <;> omega
  refine ⟨_,block_run ok,⟨?_,?_,?_⟩,?_,?_,?_⟩
  all_goals try cases mark <;> rfl
  · cases mark <;> exact iter.one
  intro j hj
  exact after_fixed (by cases mark <;> simp [adjust,Fixed] <;> omega) _ _

end Word3.Rank.Deploy.Job
