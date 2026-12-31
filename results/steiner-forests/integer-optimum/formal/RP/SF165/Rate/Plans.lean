import RP.SF165.Rate.Menu

/-! Feasible actions use sparse convex combinations of complete fourteen-dimensional
menu entries. All sums are exact, so the downstream ledger need only use the stated
sigma, with no separate error for the mean of a plan. -/
namespace R65.Rate
open Cfg

def C : ℚ := 1+w
def pureBase : ℚ := 2*a/3
def bonusFloor : ℚ := 54/100
def bonusMax : ℚ := 446729640428173/805306368000000

def spend (c : ℚ) : ℚ :=
  max (max ((a+c+rate)/2) (a/3+c+rate))
    (max (3*(a+c)/8+rate) (max ((a+9*c)/12+2*rate) rate))

def Plan.half (P : Plan) := (a+P.c)/2
def Plan.rest (P : Plan) := P.y-P.z-P.U-P.ell

def idle : Plan := ⟨0,doc+ex,0,0,0,0,0,0,0,0,0,0,0,0⟩

def Plan.avg (m : W3) (p : Three Plan) : Plan :=
  ⟨m.avg (fun i => (p i).c),m.avg (fun i => (p i).x),
   m.avg (fun i => (p i).y),m.avg (fun i => (p i).z),
   m.avg (fun i => (p i).L),m.avg (fun i => (p i).D),
   m.avg (fun i => (p i).J),m.avg (fun i => (p i).lam),
   m.avg (fun i => (p i).U),m.avg (fun i => (p i).ell),
   m.avg (fun i => (p i).rho),m.avg (fun i => (p i).g1),
   m.avg (fun i => (p i).g2),m.avg (fun i => (p i).far)⟩

inductive Permits (role : Role) : Plan → Prop
  | atom {p : Plan} : p ∈ menu role → Permits role p
  | combine {m : W3} {p : Three Plan} :
      m.Good → (∀ i, Permits role (p i)) → Permits role (Plan.avg m p)

abbrev Mix := List (ℕ × ℕ)
def mass : Mix → ℕ
  | [] => 0
  | (_,v)::ls => v + mass ls

def Mix.ok (l : Mix) (k : Role) :=
  l.length ≤ 19 ∧ mass l = scale ∧ ∀ q ∈ l, q.1 < (menu k).length ∧ 0 < q.2
instance (l : Mix) (k : Role) : Decidable (Mix.ok l k) := by unfold Mix.ok; infer_instance

def ratio (x y : ℕ) := (x:ℚ)/(x+y:ℕ)
theorem ratio_ok (x y : ℕ) : 0 ≤ ratio x y ∧ ratio x y ≤ 1 := by
  constructor
  · unfold ratio; positivity
  by_cases he : x+y=0
  · simp [ratio,he]
  exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he) : (0:ℚ) < (x+y:ℕ))).mpr
    (by exact_mod_cast Nat.le_add_right x y)

def mixW (x y : ℕ) : W3 := ⟨ratio x y,1-ratio x y,0⟩
def pick (k : Role) (i : ℕ) := ((menu k)[i]?).getD idle

def blend (k : Role) : Mix → Plan
  | [] => idle
  | (i,v)::ls => Plan.avg (mixW v (mass ls)) (tri (pick k i) (blend k ls) idle)

theorem idle_ok (k : Role) : idle ∈ menu k := by cases k <;> decide +kernel
theorem pick_ok (k : Role) (i : ℕ) : pick k i ∈ menu k := by
  unfold pick
  cases h : (menu k)[i]? with
  | none => exact idle_ok k
  | some p => exact List.mem_of_getElem? h

theorem blend_ok (k : Role) (ls : Mix) : Permits k (blend k ls) := by
  induction ls with
  | nil => exact .atom (idle_ok k)
  | cons q ls ih =>
    obtain ⟨i,v⟩ := q
    rw [blend]
    apply Permits.combine
    · have h := ratio_ok v (mass ls)
      unfold W3.Good mixW
      exact ⟨h.1,sub_nonneg.mpr h.2,le_rfl,by ring⟩
    · intro j
      rcases three_cases j with rfl|rfl|rfl
      · exact .atom (pick_ok k i)
      · exact ih
      · exact .atom (idle_ok k)

def primary := menu .anchored ++ menu .upgrade
def full := menu .ordinary ++ primary

end R65.Rate
