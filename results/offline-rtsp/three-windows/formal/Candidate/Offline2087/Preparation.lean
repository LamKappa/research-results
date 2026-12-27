import Candidate.Offline2087.Agreement
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment Growth

/-- The ordinary input of a single reward walk. D is any supplied
diameter bound. The program has no history, dual or comparison inputs. -/
structure Request (V : Type) where
  vs : List V
  root : V
  d : Space V
  p : V → Rat
  y : V → Rat
  F : Fund V
  D : Rat

namespace Request
variable {V : Type} (q : Request V)

structure Valid : Prop where
  full : ∀ v, v ∈ q.vs
  nodup : q.vs.Nodup
  diameter : Diameter q.d q.D
  nonneg : ∀ v ∈ q.vs, 0 ≤ q.p v
  zero : q.p q.root=0
  cuts : RootCuts q.vs q.root q.F q.y

def major (x : Rat) := x.floor.toNat+1
theorem major_le (x : Rat) : x < (major x:Rat) := by
  have a := Rat.lt_floor_add_one x
  have e := Rat.intCast_le_intCast.mpr (show x.floor+1 ≤ ((major x:Nat):Int) by
    unfold major;omega)
  rw [Rat.intCast_natCast] at e;grind

def edges := Network.complete q.vs
def X := fare q.d
def paid := Flow.scaled q.vs q.p
def total := (q.vs.map q.paid).sum
def K := 2^(20*(q.vs.length+1))*(1+q.total)
def R := 10*(q.edges.length+1)*(q.K+1)^2+2+major (traffic q.F)
def U := Growth.denominator q.edges q.X q.R
def span := q.U*q.K
def mesh := q.span*q.span+q.span+2*q.U*q.total+2
def top := q.mesh*(2*q.vs.length*major q.D+1)
def scaled (v : V) := (q.paid v:Rat)
def target := quota q.vs q.p q.y
def promised := quota q.vs q.scaled q.y
def gainScale : Rat := Flow.common q.p q.vs

theorem K_pos : 0<q.K := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
theorem R_pos : 0<q.R := by unfold R;omega
theorem U_pos : 0<q.U :=
  Rat.natCast_pos.mp (radix_positive _ _ q.R_pos)
theorem amount_le : traffic q.F ≤ (q.R:Rat) :=
  Rat.le_trans (Rat.le_of_lt (major_le _))
    (Rat.natCast_le_natCast.mpr (by unfold R;omega))
theorem large : 2*q.K*q.K < q.R := by
  have s : q.K ≤ q.K+1 := Nat.le_succ _
  have a := Nat.mul_le_mul s s
  have z := Nat.mul_le_mul (show 2 ≤ 10*(q.edges.length+1) by omega) a
  unfold R
  rw [Nat.pow_two,Nat.mul_assoc 2 q.K q.K]
  omega
theorem span_le : q.span < q.mesh := by unfold mesh;omega
theorem mesh_pos : 0<q.mesh := by have := q.span_le;omega
theorem small_spacing : q.span*q.span < q.mesh := by unfold mesh;omega
theorem low_room : 2*q.U*q.total < q.mesh*q.mesh := by
  have p := Nat.mul_le_mul_left q.mesh q.mesh_pos
  have s : 2*q.U*q.total < q.mesh := by unfold mesh;omega
  omega
theorem gainScale_pos : 0<q.gainScale := Rat.natCast_pos.mpr (Flow.common_positive ..)

variable {q}
theorem Valid.nonnegative (h : q.Valid) : 0≤q.D :=
  Rat.le_trans (q.d.pos q.root q.root) (h.diameter ..)
theorem Valid.scaled (h : q.Valid) (v : V) :
    q.scaled v=q.gainScale*q.p v := Flow.integral_capacity h.nonneg v (h.full v)

theorem Valid.zero_root (h : q.Valid) : q.scaled q.root=0 := by
  rw [h.scaled,h.zero,Rat.mul_zero]

theorem Valid.promised (h : q.Valid) : q.promised=q.gainScale*q.target := by
  unfold Request.promised target quota
  rw [←sum_left];apply sumOn_congr;intro v _
  rw [h.scaled,Rat.mul_assoc]

theorem Valid.transfer [DecidableEq V] (h : q.Valid) (l : List V) :
    gain q.vs q.scaled l=q.gainScale*gain q.vs q.p l := by
  unfold gain;rw [←sum_left];apply sumOn_congr
  intro v _
  rw [h.scaled];split <;> grind

theorem Valid.all (h : q.Valid) : q.target ≤ sumOn q.vs q.p := by
  apply sumOn_mono;intro v m
  have e := Rat.mul_le_mul_of_nonneg_left (h.cuts.cov v m).2 (h.nonneg v m)
  rwa [Rat.mul_one] at e

variable (q) [DecidableEq V]

def changed := perturb q.edges q.X q.R
def ordinary (t : Rat) : Instance V := ⟨q.vs,q.root,q.scaled,q.changed,t⟩
def test (j : Nat) :=
  decide (q.promised ≤ prize q.vs q.scaled q.root (q.ordinary (sample q.mesh j)).run.read.out)
def split := Polytope.binaryMin q.test q.top
def low := sample q.mesh (q.split-1)
def high := sample q.mesh q.split

def proofData (h : q.Valid) : Test (Edge V) where
  l := q.edges
  c := q.changed
  B := q.K
  D := q.U
  positive := q.U_pos
  encoded _ m := integral _ _ q.R_pos m
  size := q.K_pos
  ind := independent (l:=q.edges) (simple_edges h.nodup) q.X q.large

def scene (h : q.Valid) : Scene V :=
  ⟨q.vs,q.root,q.paid,q.proofData h⟩

def illuminated := q.edges.any (fun e => decide (0<q.X e))

def order :=
  if q.target ≤ 0 then []
  else if q.illuminated then
    useTwo q.vs q.d q.scaled q.root q.promised
      (q.ordinary q.low).run.read.out (q.ordinary q.high).run.read.out
  else q.vs

end Request
end Offline2087.Quota
