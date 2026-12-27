import Candidate.Offline2087.SlopeLocate
import Candidate.Offline2087.SlopeResult

namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Network Growth Quota
variable {V : Type} [DecidableEq V] {b : Scene V} {x y z : Rat} {q : Request V}

structure Interior (b : Scene V) (x y z : Rat) : Prop where
  start : x<z
  stop : z<y
  short : SmallPoint b.test.height z
  lower : Gap b.test.height x z
  upper : Gap b.test.height y z
  before : ∀ t, x≤t → t<z → (b.atPrice t).run.read=(b.atPrice x).run.read
  after : ∀ t, z<t → t≤y → (b.atPrice t).run.read=(b.atPrice y).run.read

omit [DecidableEq V] in
theorem sub_gap {F : Nat} {t : Rat} (a : Gap F x y)
    (m : (x≤t ∧ t<y) ∨ (y<t ∧ t≤x)) : Gap F t x := by
  constructor
  · by_cases p : t=x
    · rw [p];exact a.seed
    · exact a.clear _ (by grind)
  · intro v h;exact a.clear _ (by grind)

theorem interior_of_short (r : b.Ready) (p : 0<x) (s : x<y)
    (l : ¬SmallPoint b.test.height x) (u : ¬SmallPoint b.test.height y)
    (unique : ∀ a c, SmallPoint b.test.height a → SmallPoint b.test.height c →
      x≤a ∧ a≤y → x≤c ∧ c≤y → a=c)
    (pos : x≤z ∧ z≤y) (critical : SmallPoint b.test.height z) : Interior b x y z := by
  have nx : x≠z := by intro e;exact l (e ▸ critical)
  have ny : y≠z := by intro e;exact u (e ▸ critical)
  have lo : Gap b.test.height x z := by
    refine ⟨l,fun k e a => ?_⟩
    have := unique k z a critical (by grind) pos;grind
  have hi : Gap b.test.height y z := by
    refine ⟨u,fun k e a => ?_⟩
    have := unique k z a critical (by grind) pos;grind
  refine ⟨by grind,by grind,critical,lo,hi,?_,?_⟩
  · intro t h k
    exact locally_fixed r (by grind) (by grind) (sub_gap lo (.inl ⟨h,k⟩))
      ⟨l,fun _ e => lo.clear _ (by grind)⟩
  · intro t h k
    exact locally_fixed r (by grind) (by grind) (sub_gap hi (.inr ⟨h,k⟩))
      ⟨u,fun _ e => hi.clear _ (by grind)⟩

/-- The zero is calculated from the two arithmetic values of the
first sign discrepancy. It never has to be guessed. -/
def knot (q : Request V) :=
  let m := marks (endRange q)
  crossing (parameters q).1 (parameters q).2 m.1 m.2

theorem isolated (h : q.Valid) (u : Perturbation q.d q.changed q.F q.D) (pos : 0<q.target) :
    Interior (q.scene h) (parameters q).1 (parameters q).2 (knot q) := by
  have valid := ((program h u).maintains (N:=q.top)
    ((ballot _ _).trans (h.low u pos)) ((ballot _ _).trans (h.high u)) (tests q.vs+1)).1
  let i := (indices q).1
  let j := (indices q).2
  let a := sample q.mesh i
  let c := sample q.mesh j
  have eq : i+1=j := (bounds h u pos).1
  have adj := sample_gap q.small_spacing i
  rw [eq] at adj
  have ne : signs (report q i).2≠signs (report q j).2 := by
    intro p
    have k := decisions q i j p
    have l : (report q i).1=false := valid.endpoints.1
    have r : (report q j).1=true := valid.endpoints.2
    rw [l,r] at k;contradiction
  obtain ⟨w,d,k,m⟩ := (traces (q:=q) i j (by omega) 0 (Nat.zero_le _)).witness ne
  have e : marks (endRange q)=(w,d) := by
    have v : endRange q=interval (report q) i j := valid.1
    rw [v,marks]
    change (first (report q i).2 (report q j).2).getD _=_
    rw [k];rfl
  have lock : Lock (q.scene h) a c (report q i).2 (report q j).2 :=
    (matching_prefix (h.ready u) (Rat.le_of_lt (sample_positive q.mesh_pos _))
      (Rat.le_of_lt (sample_positive q.mesh_pos _)) (Nat.le_refl (q.scene h).steps)).1
  have small := (lock.pin k).zero m
  unfold knot;rw [e]
  exact interior_of_short (h.ready u) (sample_positive q.mesh_pos i) adj.1
    (sample_generic q.span_le i) (sample_generic q.span_le j)
    (fun _ _ e f => at_most_one adj.2 e f) (enclosed adj.1 m) small

theorem exact_history (h : q.Valid) (u : Perturbation q.d q.changed q.F q.D)
    (pos : 0<q.target) :
    let b := q.scene h
    let x := (parameters q).1
    let y := (parameters q).2
    ∃ l, Neighbor q.vs q.root q.scaled (q.ordinary x).run.read (q.ordinary y).run.read l
      q.changed (knot q) ∧ homeAmount q.root (history l)≤2*q.D ∧
      (∀ e, Quota.load (history l) e≤q.changed e) ∧ Interior b x y (knot q) := by
  have r := h.ready u
  have a := isolated h u pos
  have p : 0<(parameters q).1 := sample_positive q.mesh_pos _
  have z : 0≤knot q := by have := a.start;grind
  have t := Rat.le_trans z (Rat.le_of_lt a.stop)
  obtain ⟨v,e,k⟩ := chamber r (Rat.le_of_lt p) z a.lower
  obtain ⟨w,f,j⟩ := chamber r t z a.upper
  have q₀ := exact_pair r z e f (increasing u) u.diameter
  rw [k,j] at q₀
  exact ⟨v.log,q₀.1,q₀.2.1,q₀.2.2,a⟩
end Offline2087.Parametric
