import Candidate.Offline2087.LPProgram
import Candidate.Offline2087.MaskProgram

/-! Finite integer rows. The separating step scans the stored rows
and the exact feasibility decision also covers an empty interior. -/
namespace Offline2087.LP
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope OnlineRTSP.Bit OnlineRTSP.Stack
open Program

variable {E : Type}

def sizeRow (l : List E) (v : Plane E) := (l.map (fun a => (v.normal a).natAbs)).sum
def bound (l : List E) (P : List (Plane E)) := (P.map (sizeRow l)).sum + 1
def explicit (l : List E) (P : List (Plane E)) : SelectRule E :=
  fun eps => scanPlanes l P eps
def find [DecidableEq E] (l : List E) (seed : E) (B : Nat) (P : List (Plane E)) :=
  recover l seed l B (bound l P) (explicit l P)

theorem amount_ge {A : Type} (l : List A) (f : A → Nat) {v : A} (m : v ∈ l) :
    f v ≤ (l.map f).sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with h|h
    · subst v;omega
    · have := ih h;omega

theorem bounded (l : List E) (P : List (Plane E)) : modest l (bound l P) P := by
  intro a u i v
  have t := Nat.le_trans (amount_ge l (fun j => (a.normal j).natAbs) v)
    (amount_ge P (sizeRow l) u)
  have k : (((a.normal i).natAbs:Nat):Rat) ≤ (bound l P:Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans t (Nat.le_succ _))
  rw [← Rat.intCast_natCast] at k
  unfold Polytope.mag normal
  by_cases h : 0 ≤ a.normal i
  · rw [show ((a.normal i).natAbs:Int)=a.normal i by omega] at k
    have := Rat.intCast_nonneg.mpr h;grind
  · rw [show ((a.normal i).natAbs:Int) = -a.normal i by omega,Rat.intCast_neg] at k
    have := Rat.intCast_le_intCast.mpr (show a.normal i ≤ (0:Int) by omega)
    rw [Rat.intCast_zero] at this;grind

theorem find_spec [DecidableEq E] {l : List E} (full : ∀ v, v ∈ l) (nd : l.Nodup)
    (seed : E) (B : Nat) (P : List (Plane E)) :
    match find l seed B P with
    | none => ¬Substantial l B P
    | some x => valid l (boxed l B P) (Stored.lookup 0 x) ∧
                isolated l (boxed l B P) (Stored.lookup 0 x) :=
  Conditions.solves (pool:=l) (seed:=seed) (K:=bound l P) (sep:=explicit l P)
    ⟨full,nd,full _,fun t _ => scan_right l P B t,bounded l P,Nat.zero_lt_succ _⟩

scoped instance planeCode [Codec E] [Indexed E] : Codec (Plane E) :=
  ⟨fun p => encode (storePlane (universeOf E) p)⟩

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [cvx : ∀ i, Indexed (V i)]
    {P : ∀ i, List (Plane (V i))} {p : ∀ i, Plane (V i)}

omit dv fv in
theorem view (z : Calc n s p) :
    Calc n s (fun i => storePlane (universeOf (V i)) (p i)) := z

omit dv fv in
theorem store (h : Universe n s V) (a : Apply n s (fun i => (p i).normal))
    (t : Ready n s (fun i => (p i).limit)) : Calc n s p :=
  (h.data.save a).pair t.calc

theorem sizeCode (h : Universe n s V) (z : Calc n s p) :
    Ready n s (fun i => sizeRow (universeOf (V i)) (p i)) := by
  have t := view z
  have r := h.lookup (f:=fun i => (p i).normal) t.fst (t.code.const (0:Int)).calc
  apply Program.wordSum h.data (f:=fun i v => ((p i).normal v).natAbs)
  intro J y k x ctx val
  exact (r k x ctx val).use.natAbs.calc

theorem boundCode (h : Universe n s V) (z : Calc n s P) :
    Ready n s (fun i => bound (universeOf (V i)) (P i)) := by
  have q : Apply n s (fun i => sizeRow (universeOf (V i))) :=
    fun ⦃_ _⦄ k _ ctx v => (sizeCode (h.pull k ctx) v).calc
  exact (Program.wordSum z q).add (z.code.const 1)

theorem scan (h : Universe n s V) (z : Calc n s P) :
    SelectTime n s (fun i => universeOf (V i))
      (fun i => explicit (universeOf (V i)) (P i)) := by
  intro J y k eps v ctx e x
  have t := h.pull k ctx
  have found : Calc (fun j => n (k j)) y
      (fun j => scanPlanes (universeOf (V (k j))) (P (k j)) (eps j) (v j)) := by
    unfold scanPlanes
    apply (z.pull k ctx).find
    intro y' a ctx'
    have p := view a
    have pool := t.pull Visit.i ctx'
    have s := pool.coeffs (plane:=fun j => j.a) p
    have w := pool.data.dot s (x.pull Visit.i ctx')
    exact (p.snd.use.ofInt.ratAdd (e.pull Visit.i ctx')).ratLt w
  apply PT.same found
  intro j
  unfold explicit
  dsimp only
  cases scanPlanes (universeOf (V (k j))) (P (k j)) (eps j) (v j) <;> rfl

theorem find_code {a : ∀ i, V i} {B : I → Nat}
    (h : Universe n s V) (seed : Calc n s a) (cap : Ready n s B) (z : Calc n s P) :
    Calc n s (fun i => find (universeOf (V i)) (a i) (B i) (P i)) :=
  point_program (scan h z) h h.data seed cap (boundCode h z)

end Offline2087.LP
