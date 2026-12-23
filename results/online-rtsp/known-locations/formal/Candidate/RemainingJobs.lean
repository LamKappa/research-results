import Candidate.ClockReturn
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}

variable {vs : List V} {pending : V → Bool} {B q : Rat}

variable {left : V → List V} {done : List V} {id0 : Nat}

variable {c : Cell} {J : Nat}

def activePoints (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (done : List V) := survivors pool o (project d se t o) done

def oldLength (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V) (left : V → List V)
    (a : Ball V) :=
  let x := center d se t o a
  via d x x (left x)

def oldSum (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V) (left : V → List V) :=
  sumOn (labelList se t) (oldLength d se t o left)

structure Outstanding (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (done : List V) (left : V → List V) : Prop where
  unique : ∀ a ∈ labelList se t, (left (center d se t o a)).Nodup
  status : ∀ a ∈ labelList se t, ∀ z, z ∈ left (center d se t o a) ↔
    z ∈ cell d pool se t a ∧ z≠center d se t o a ∧ z ∉ done
  cap : ∀ a ∈ labelList se t, oldLength d se t o left a ≤ 3/2*muAt d pool se t a

theorem Outstanding.stock (b : Outstanding d pool se t o done left) : Inventory d pool se t o left :=
  ⟨b.unique,fun a m _ k => ((b.status a m _).mp k).1,
    fun a m e => ((b.status a m _).mp e).2.1 rfl⟩

theorem Outstanding.shortened (b : Outstanding d pool se t o done left)
    (h : Geometry d pool o se s t K) :
    Shortened d pool se t (activePoints d pool se t o done) left := by
  intro x p a k
  have v := h.assembly.coarse.ok.label k
  have eq := (paired_back h.assembly (active_subset d pool se t o done p) v).mp k
  rw [←eq];exact b.cap _ v

theorem Outstanding.closed (b : Outstanding d pool se t o done left)
    (h : Geometry d pool o se s t K) (hit : a ∈ labelList se t)
    (off : center d se t o a ∉ activePoints d pool se t o done) :
    oldLength d se t o left a=0 := by
  have v : left (center d se t o a)=[] := by
    cases eq : left (center d se t o a) with
    | nil => rfl
    | cons z l =>
      have w := (b.status a hit z).mp (by rw [eq];exact .head _)
      obtain ⟨q,k⟩ := cell_iff.mp w.1
      have p := (h.todos done).2.2 z q w.2.2
      rw [project_eq k] at p;exact False.elim (off p)
  simp only [oldLength,v,via_nil,d.diag]

theorem Outstanding.paid (b : Outstanding d pool se t o done left)
    (h : Geometry d pool o se s t K) (all : ∀ x, x ∈ pool) (unit : totalPrice d pool se t=1) :
    totals (balanceBook d pool se t o (activePoints d pool se t o done) left) =
      oldSum d se t o left := by
  let X := activePoints d pool se t o done
  have sub : X ⊆ backbone d pool se t o := active_subset ..
  have nd : X.Nodup := (h.todos done).1
  rw [total_residual h all unit sub nd (b.shortened h),
    split_by_group h.assembly nd sub _ (fun x _ p => by simp [residueAt,p])]
  apply sumOn_congr
  intro a m;split
  · rename_i k
    have p := (cell_iff.mp (contact_iff.mp (h.assembly.center m)).1).2
    simp only [residueAt,k,p,Option.isSome_some,and_self,ite_true,oldLength]
  · exact (b.closed h m (by assumption)).symm

end OnlineRTSP.Geo
