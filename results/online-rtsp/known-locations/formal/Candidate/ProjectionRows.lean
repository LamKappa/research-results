import Candidate.JetRegion
namespace OnlineRTSP.Enclose

structure Row where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

abbrev HalfLine := Int × Int

def Row.allows (r : Row) (u v : Rat) :=
  (r.a:Rat)+(r.b:Rat)*u+(r.c:Rat)*v ≤ 0

def pair (r s : Row) : HalfLine :=
  (r.b*s.a-s.b*r.a,r.b*s.c-s.b*r.c)

def projected (r : Row) (m : List Row) : List HalfLine :=
  if r.b<0 then [] else
    (r.a,r.c)::(if r.b=0 then [] else (m.filter (fun s => decide (s.b<0))).map (pair r))

def collapse (m : List Row) := m.flatMap fun r => projected r m

def excludes (p q : HalfLine) :=
  decide (q.2>0 ∧ q.2*p.1-p.2*q.1>0)

def refuted (p : HalfLine) (m : List HalfLine) :=
  if p.1 ≤ 0 then false else if 0 ≤ p.2 then true else m.any (excludes p)

def reject (m : List Row) :=
  let v := collapse m
  v.any (fun p => refuted p v)

variable {l : List Row} {r s : Row} {u v : Rat} {p : HalfLine} {h : List HalfLine}

def freeAt (p : HalfLine) (v : Rat) := (p.1:Rat)+(p.2:Rat)*v ≤ 0

theorem pair_valid (a : r.allows u v) (b : s.allows u v) (x : 0 ≤ r.b) (y : s.b ≤ 0) :
    freeAt (pair r s) v := by
  have x0 : 0 ≤ (r.b:Rat) := by simpa only [Rat.intCast_zero] using Rat.intCast_le_intCast.mpr x
  have y0 : 0 ≤ -(s.b:Rat) := by
    have t := Rat.intCast_le_intCast.mpr y
    rw [Rat.intCast_zero] at t;grind
  have i := Rat.mul_le_mul_of_nonneg_left a y0
  have j := Rat.mul_le_mul_of_nonneg_left b x0
  simp only [freeAt,pair,Rat.intCast_mul,Rat.intCast_sub]
  grind

theorem permit (nn : 0 ≤ u) (holds : ∀ r ∈ l, r.allows u v) (p : HalfLine)
    (m : p ∈ collapse l) : freeAt p v := by
  obtain ⟨r,b,k⟩ := List.mem_flatMap.mp m
  unfold projected at k
  split at k
  · contradiction
  rename_i ge
  have lo : 0 ≤ r.b := by omega
  rcases List.mem_cons.mp k with rfl|k
  · have a := holds r b
    have pos : 0 ≤ (r.b:Rat) := by simpa only [Rat.intCast_zero] using Rat.intCast_le_intCast.mpr lo
    have := Rat.mul_nonneg pos nn
    unfold Row.allows at a
    dsimp only [freeAt];grind
  · split at k
    · contradiction
    · obtain ⟨s,i,rfl⟩ := List.mem_map.mp k
      obtain ⟨m,w⟩ := List.mem_filter.mp i
      exact pair_valid (holds _ b) (holds _ m) lo (Int.le_of_lt (of_decide_eq_true w))

theorem not_empty (pos : 0 ≤ v) (holds : ∀ q ∈ h, freeAt q v) (m : p ∈ h) :
    refuted p h≠true := by
  have a := holds _ m
  unfold refuted
  split
  · decide
  rename_i violation
  have p0 := Rat.intCast_lt_intCast.mpr (show 0 < p.1 by omega)
  rw [Rat.intCast_zero] at p0
  split
  · rename_i r
    have b := Rat.intCast_le_intCast.mpr r
    rw [Rat.intCast_zero] at b
    have := Rat.mul_nonneg b pos
    unfold freeAt at a;grind
  · rename_i r
    intro hit
    obtain ⟨q,t,e⟩ := List.any_eq_true.mp hit
    have ⟨b,c⟩ := of_decide_eq_true e
    have b0 := Rat.intCast_lt_intCast.mpr b
    have f := Rat.intCast_lt_intCast.mpr c
    have g := Rat.intCast_lt_intCast.mpr (show p.2 < 0 by omega)
    rw [Rat.intCast_zero] at b0 g
    rw [Rat.intCast_zero,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_mul] at f
    have i := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt b0)
    have j := Rat.mul_le_mul_of_nonneg_left (holds _ t) (show 0 ≤ -(p.2:Rat) by grind)
    grind

theorem impossible (bad : reject l=true) (a : 0 ≤ u) (b : 0 ≤ v)
    (sat : ∀ r ∈ l, r.allows u v) : False := by
  obtain ⟨p,m,hit⟩ := List.any_eq_true.mp bad
  exact not_empty b (permit a sat) m hit

end OnlineRTSP.Enclose
