import StaticCore.SingletonCuts
namespace OnlineRTSP.Join
open Network

variable {V E : Type} [DecidableEq V] {p : Instance V E} {l : List E} {x : E → Rat}

def incidentRow (p : Instance V E) (v : V) (e : E) : Rat :=
  if atVertex p v e then 1 else 0

def degree (p : Instance V E) (l : List E) (v : V) := sumOn l (incidentRow p v)
def loadNames (p : Instance V E) (vs : List V) (e : E) :=
  sumOn vs (fun v => incidentRow p v e)

theorem degree_size (p : Instance V E) (l : List E) (v : V) :
    degree p l v = ((l.filter (atVertex p v)).length:Rat) := by
  have h := sum_mask l (atVertex p v) (fun _ => 1)
  rw [sumOn_constant,Rat.mul_one] at h
  exact h.symm

theorem incident_eq (p : Instance V E) (v : V) (h : E → Rat) (l : List E) :
    weight l h (incidentRow p v)=bill l (atVertex p v) h := by
  apply sumOn_congr;intro i _
  unfold incidentRow chooseOn;split <;> grind

theorem twice_touched {v : V} (small : ∀ e ∈ l, x e < 1) (h : Tight p l x (point v)) :
    2 ≤ degree p l v := by
  have t : bill l (atVertex p v) x = 1 := h.2
  rw [degree_size]
  rw [←sum_mask] at t
  cases e : l.filter (atVertex p v) with
  | nil =>
    rw [e] at t
    change (0:Rat) = 1 at t;grind
  | cons i u =>
    cases u with
    | nil =>
      rw [e] at t
      have m : i ∈ l.filter (atVertex p v) := by rw [e];exact .head _
      have r := small i (List.mem_filter.mp m).1
      change x i+0=1 at t
      grind
    | cons j u =>
      exact Rat.natCast_le_natCast.mpr (by simp : 2 ≤ (i::j::u).length)

theorem names_bound (p : Instance V E) {vs : List V} (nd : vs.Nodup) (e : E) :
    loadNames p vs e ≤ 2 ∧
      (loadNames p vs e=2 → (p.ends e).1 ∈ vs ∧ (p.ends e).2 ∈ vs) := by
  let hits := fun i v : V => if i=v then (1:Rat) else 0
  have one (i : V) : sumOn vs (hits i) ≤ 1 := indicator_le_one nd i (by grind)
  have eq (i : V) (a : sumOn vs (hits i) = 1) : i ∈ vs := by
    by_cases m : i ∈ vs
    · exact m
    have c := sumOn_congr vs (f:=hits i) (g:=fun _ => 0)
      (fun v mv => by have ne : i≠v := by intro k;subst v;contradiction
                      simp [hits,ne])
    rw [all_zero] at c;grind
  have q := sumOn_mono vs (f:=fun v => incidentRow p v e)
    (g:=fun v => hits (p.ends e).1 v+hits (p.ends e).2 v) (fun v _ => by
      unfold incidentRow atVertex cross point hits;grind)
  rw [sumOn_add] at q
  have left := one (p.ends e).1
  have right := one (p.ends e).2
  unfold loadNames
  refine ⟨by grind,fun h => ⟨eq _ (by grind),eq _ (by grind)⟩⟩

theorem balance_rows {vs : List V} (nd : vs.Nodup)
    (low : ∀ v ∈ vs, 2 ≤ degree p l v) (size : l.length ≤ vs.length) :
    l.length=vs.length ∧
    (∀ v ∈ vs, degree p l v=2) ∧
    (∀ i ∈ l, (p.ends i).1 ∈ vs ∧ (p.ends i).2 ∈ vs) := by
  have eq : sumOn vs (degree p l)=sumOn l (loadNames p vs) :=
    commute vs l (fun v e => incidentRow p v e)
  have up : ∀ e ∈ l, loadNames p vs e ≤ 2 := fun i _ => (names_bound p nd i).1
  have a := sumOn_mono _ low
  have b := sumOn_mono _ up
  have c := Rat.natCast_le_natCast.mpr size
  rw [sumOn_constant] at a b
  have equal : (l.length:Rat) = (vs.length:Rat) := by grind
  refine ⟨Rat.natCast_inj.mp equal,?_,?_⟩
  · have h := equal_when_equal low (by rw [sumOn_constant];grind)
    exact fun i m => (h i m).symm
  · have h := equal_when_equal up (by rw [sumOn_constant];grind)
    exact fun i m => (names_bound p nd i).2 (h i m)

theorem incident_pair {v : V} (d : degree p l v=2) :
    ∃ a b, l.filter (atVertex p v)=[a,b] := by
  rw [degree_size] at d
  have eq := Rat.natCast_inj.mp (show ((l.filter (atVertex p v)).length:Rat)=(2:Nat) from d)
  generalize l.filter (atVertex p v)=s at *
  cases s with
  | nil => contradiction
  | cons a l =>
    cases l with
    | nil => simp at eq
    | cons b l =>
      have : l=[] := by simpa using eq
      subst l;exact ⟨a,b,rfl⟩

end OnlineRTSP.Join
