import BOne.HeaderRead

/-! A common enumeration of distinct source and target values, without
quotienting the eventual output. All indices used to read the deployed
labels or weight arrays are positions in the original lists. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8300
namespace BOne.Window
open Word3 Word3.Ram Word3.Rank.Deploy Word3.Collision Word3.Grouped
open BOne.Size (order)
variable {κ p m k w U cut : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}

inductive Side where | lhs | rhs | dst
  deriving DecidableEq

namespace Side

def ctr : Side → ℕ
  | lhs => header order
  | rhs => header order+1
  | dst => header order+2

def src (n : ℕ) : Side → ℕ
  | lhs => reps order
  | rhs => reps order+n
  | dst => reps order+2*n

def len (s : Side) (v : Instance) := match s with
  | lhs => v.a
  | rhs => v.b
  | dst => v.c

def items (s : Side) (v : Instance) : Fin (s.len v) → ℤ :=
  match s with
  | lhs => v.A
  | rhs => v.B
  | dst => v.C

def globalIndex (s : Side) (v : Instance) : Fin (s.len v) → Fin (Rank.Raw.total v) :=
  match s with
  | lhs => fun i => (i.castAdd v.b).castAdd v.c
  | rhs => fun i => (Fin.natAdd v.a i).castAdd v.c
  | dst => fun i => Fin.natAdd (v.a+v.b) i

def vector {p d : ℕ} (s : Side) (D : Rank.Data ℤ p d) := match s with
  | lhs => D.x
  | rhs => D.y
  | dst => D.z

def keysOf {p d : ℕ} (s : Side) (D : Rank.Data ℤ p d) := match s with
  | lhs => D.left
  | rhs => D.right
  | dst => D.target

variable (s : Side) (r : Page T w U)
abbrev slots := primaries (s.items r.inst)
abbrev count := (s.slots r).length
def ix (i : Fin (s.count r)) := (s.slots r).get i
def row (i : Fin (s.count r)) := s.items r.inst (s.ix r i)
def position (i : Fin (s.count r)) := s.globalIndex r.inst (s.ix r i)
def massAt (s : Side) (r : Page T w U) := match s with
  | lhs => r.f
  | rhs => r.g
  | dst => fun _ : ℤ => 1

theorem keys_eq : s.keysOf r.D = keys (s.items r.inst) := by cases s <;> rfl

theorem enumerated (i : Fin (s.count r)) :
    s.row r i = (unique (s.items r.inst)).get ⟨i.val,by simp [unique]⟩ := by
  simp [row,ix,slots,unique,List.get_eq_getElem]

theorem in_keys (i : Fin (s.count r)) : s.row r i ∈ s.keysOf r.D :=
  (s.keys_eq r).symm ▸ key_mem _ _

theorem complete (a : ℤ) (ha : a ∈ s.keysOf r.D) : ∃ i, s.row r i = a := by
  rw [s.keys_eq r] at ha
  obtain ⟨i,h,ha⟩ := List.mem_map.mp (unique_mem.mpr ha)
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
  exact ⟨j,(congrArg (s.items r.inst) hj).trans ha⟩

theorem distinct : Function.Injective (s.row r) := by
  intro i j h
  rw [s.enumerated r i,s.enumerated r j] at h
  have e := List.nodup_iff_injective_get.mp (Collision.nodup (s.items r.inst)) h
  have hx := congrArg Fin.val e
  exact Fin.ext hx

theorem cap : s.len r.inst ≤ r.n := by
  cases s
  · exact r.x.ready.admissible.lengthA
  · exact r.x.ready.admissible.lengthB
  · exact r.x.ready.admissible.lengthC

theorem count_le : s.count r ≤ r.n := (primaries_length _).trans (s.cap r)

theorem weight_bound (i : Fin (s.count r)) :
    (s.massAt r (s.row r i)).natAbs ≤ (r.n+2)^U := by
  cases s
  · exact r.hf _
  · exact r.hg _
  · exact Nat.one_le_pow _ _ (by omega)

theorem present {y : Store} (h : r.Stored y) :
    Primaries y s.ctr (s.src r.n) (s.items r.inst) := by
  cases s
  · exact h.given.1.left
  · exact h.given.1.right
  · exact h.given.1.target

theorem before : 22 ≤ s.ctr ∧ s.ctr < r.start ∧ 22 ≤ s.src r.n ∧ s.src r.n+s.count r ≤ r.j.O := by
  have h := r.control
  have hn := s.count_le r
  have h₁ := (order_of r.j).1
  have h₂ := (order_of r.j).2.1
  have e : r.j.O = reps order+3*r.n := rfl
  unfold gate at *
  cases s <;> simp only [ctr,src] <;> omega

theorem vector_at (i : Fin (s.count r)) :
    r.j.all (s.position r i) = s.vector r.D (s.row r i) := by
  have h := Resolve.View.inputs (p:=p) r.inst r.j.b (r.n^κ) r.j.q
  cases s
  · exact h.1 _
  · exact h.2.1 _
  · exact h.2.2 _

end Side
end BOne.Window
