import Candidate.GeometryBounds
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {x y : V}


def surplus (d : Space V) (s : Stage V) (x : V) (b : Ball V) := s.rad b-d.d b.1 x

def level (d : Space V) (se : List (Ball V)) (s : Stage V) (x : V) :=
  (se.map (surplus d s x)).foldr max 0

def bank (d : Space V) (se : List (Ball V)) (s : Stage V) (x y : V) :=
  min (d.d x y) (level d se s x)

def charge (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (x y : V) :=
  if sameCell d se s x y then 0 else
    match house d se s x with
    | none => 0
    | some b => diameter d (cell d pool se s b)

omit [DecidableEq V] in
theorem surplus_le (d : Space V) (s : Stage V) (x : V) (h : a ∈ se) :
    s.rad a-d.d a.1 x ≤ level d se s x := by
  induction se with
  | nil => contradiction
  | cons b l ih =>
    change _ ≤ max (s.rad b-d.d b.1 x) (level d l s x)
    rcases List.mem_cons.mp h with rfl|m
    · grind
    · have := ih m;grind

omit [DecidableEq V] in
theorem level_bound (d : Space V) (se : List (Ball V)) (s : Stage V) (x : V) :
    0 ≤ level d se s x ∧ (level d se s x=0 ∨ ∃ i ∈ se, level d se s x=s.rad i-d.d i.1 x) := by
  induction se with
  | nil => exact ⟨Rat.le_refl,.inl rfl⟩
  | cons a l ih =>
    have eq : level d (a::l) s x=max (s.rad a-d.d a.1 x) (level d l s x) := rfl
    rw [eq];constructor
    · have := ih.1;grind
    · rw [Rat.max_def];split
      · rcases ih.2 with e|⟨i,m,e⟩
        · exact .inl e
        · exact .inr ⟨i,.tail _ m,e⟩
      · exact .inr ⟨a,.head _,rfl⟩

omit [DecidableEq V] in
theorem supplier (h : house d se s x=some a) :
    ∃ i ∈ se, d.d i.1 x ≤ s.rad i ∧ level d se s x=s.rad i-d.d i.1 x := by
  obtain ⟨lo,q⟩ := level_bound d se s x
  rcases q with z|⟨i,m,p⟩
  · obtain ⟨i,m,p,_⟩ := housed h
    have := surplus_le d s x m
    exact ⟨i,m,p,by grind⟩
  · exact ⟨i,m,by grind,p⟩

omit [DecidableEq V] in
theorem bank_range (d : Space V) (se : List (Ball V)) (s : Stage V) (x y : V) :
    0 ≤ bank d se s x y ∧ bank d se s x y ≤ d.d x y := by
  have := (level_bound d se s x).1;have := d.pos x y
  unfold bank;grind

theorem Later.bank (h : Later se s t) (e : Basis pool se) (d : Space V) (x y : V) :
    Geo.bank d se s x y ≤ Geo.bank d se t x y := by
  have up := (level_bound d se t x).1
  unfold Geo.bank
  rcases (level_bound d se s x).2 with z|⟨i,m,p⟩
  · grind
  · have := h.rad e m;have := surplus_le d t x m;grind

theorem extend_to_edge (e : Basis pool se) (d : Space V) (m : a ∈ se) (hy : y ∈ pool)
    (off : s.rad a<d.d a.1 y) (T : Rat) :
    s.rad a+delay d pool se s T*speed se s a ≤ d.d a.1 y := by
  have bound := delay_ltPoint d pool se s T (p:=(a,y)) (cart_mem.mpr ⟨m,hy⟩)
  have on : hit d s (a,y)=true := decide_eq_true off
  rw [delayPoint,ite_eq_left on] at bound
  have p := e.speed_pos s m
  have q := Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt p)
  simp only at q
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at q;grind

theorem advance_bank (e : Basis pool se) (h : Valid d se s) (hy : y ∈ pool)
    (m : a ∈ se) (endOk : s.time ≤ endTime)
    (top : level d se s x=s.rad a-d.d a.1 x) (off : s.rad a < d.d a.1 y) :
    let dt := delay d pool se s endTime
    let next := tick d pool se s endTime
    bank d se s x y + dt*speed se s a ≤ bank d se next x y := by
  intro dt next
  have before := extend_to_edge e d m hy off endTime
  have rad := (tick_facts e h endOk).2.2.2.2 a
  have new := surplus_le d next x m
  have := d.tri a.1 x y
  unfold bank next dt at *
  grind

theorem charge_nonneg (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (x y : V) :
    0 ≤ charge d pool se s x y := by
  rw [charge];split
  · exact Rat.le_refl
  · split
    · exact Rat.le_refl
    · exact diameter_nonneg ..

theorem pay_endpoint (e : Basis pool se) (h : Valid d se s) (hy : y ∈ pool)
    (endOk : s.time ≤ endTime) {lo : Rat} (base : 0 ≤ lo) (cap : endTime ≤ 2*lo) :
    let dt := delay d pool se s endTime
    let next := tick d pool se s endTime
    dt*charge d pool se s x y ≤ 4*lo*(bank d se next x y-bank d se s x y) := by
  intro dt next
  have p : 0 ≤ dt := delay_pos e d endOk
  have price : 0 ≤ 4*lo := by grind
  have after := (tick_facts e h endOk).2.1.bank e d x y
  have cheap : 0 ≤ 4*lo*(bank d se next x y-bank d se s x y) :=
    Rat.mul_nonneg price (by unfold next;grind)
  by_cases z : dt=0
  · rwa [z,Rat.zero_mul]
  have sep := delay_clear e (s:=s) (d:=d) (endTime:=endTime) (show 0<dt by grind)
  rw [charge]
  split
  · rwa [Rat.mul_zero]
  · rename_i no
    split
    · rwa [Rat.mul_zero]
    · rename_i i own
      obtain ⟨j,m,p1,p2⟩ := supplier own
      have q := sep.owns m p1
      have out : s.rad j<d.d j.1 y := by
        apply Rat.not_le.mp
        intro yes;exact no (together.mpr ⟨_,q,sep.owns m yes⟩)
      have bound := advance_bank e h hy m endOk p2 out
      have ge := h.radius e (h.label own)
      have same := Option.some.inj (own.symm.trans q)
      rw [same] at ge ⊢
      change _ ≤ (2*s.time-1)*speed se s j at ge
      have k := Rat.mul_le_mul_of_nonneg_right
        (show 2*s.time-1 ≤ 4*lo by grind) (Rat.le_of_lt (e.speed_pos s m))
      have f := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans ge k) p
      have g := Rat.mul_le_mul_of_nonneg_left
        (show dt*speed se s j ≤ bank d se next x y-bank d se s x y by
          unfold next dt;grind) price
      grind

end OnlineRTSP.Geo
