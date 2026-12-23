import Candidate.SeedTime
namespace OnlineRTSP.Geo
open Network

structure Stage (V : Type) where
  time : Rat
  rad : Ball V → Rat
  rep : Ball V → Ball V

def start (V : Type) : Stage V := ⟨1,fun _ => 0,id⟩

def active {V : Type} [DecidableEq V] (s : Stage V) (a : Ball V) :=
  decide (s.rep a=a)

def area {V : Type} [DecidableEq V] (se : List (Ball V)) (s : Stage V) (r : Ball V) :=
  sumOn se (fun a => if s.rep a=r then a.2 else 0)

def speed {V : Type} [DecidableEq V] (se : List (Ball V)) (s : Stage V) (a : Ball V) :=
  area se s (s.rep a)

def labelList {V : Type} [DecidableEq V] (se : List (Ball V)) (s : Stage V) :=
  se.filter (active s)

structure Basis {V : Type} (pool : List V) (se : List (Ball V)) : Prop where
  simple : se.Nodup
  ground : ∀ a ∈ se, a.1 ∈ pool
  positive : ∀ a ∈ se, 0 < a.2

structure Valid {V : Type} [DecidableEq V] (d : Space V) (se : List (Ball V))
    (s : Stage V) : Prop where
  time : 1 ≤ s.time
  nonneg : ∀ a ∈ se, 0 ≤ s.rad a
  member : ∀ a ∈ se, s.rep a ∈ se
  fixed : ∀ a ∈ se, s.rep (s.rep a)=s.rep a
  bound : ∀ a ∈ se, ∀ b ∈ se, s.rep a=s.rep b →
    s.rad a+d.d a.1 b.1+s.rad b ≤ (2*s.time-1)*speed se s a

variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

theorem basis_seed (d : Space V) (pool : List V) (L : Rat) :
    Basis pool (seeds d pool L) := by
  obtain ⟨pw,h,_⟩ := seed_spec d pool L
  refine ⟨?_,fun _ m => (h _ m).1,fun _ m => (h _ m).2.1⟩
  have anti : ∀ a ∈ seeds d pool L, ∀ b ∈ seeds d pool L, apart d a b=true → a≠b := by
    intro a m b _ v e
    subst b
    have p := (apart_iff d a a).mp v
    rw [d.diag] at p
    have := (h a m).2.1;grind
  exact List.pairwise_iff_getElem.mpr fun i j hi hj e =>
    anti _ (List.getElem_mem hi) _ (List.getElem_mem hj)
      (List.pairwise_iff_getElem.mp pw i j hi hj e)

omit [DecidableEq V] in
theorem Basis.mass_pos (e : Basis pool se) : 0 ≤ mass se :=
  nn_sum (fun i m => Rat.le_of_lt (e.positive i m))

theorem Basis.lower (e : Basis pool se) (s : Stage V) (m : a ∈ se) : a.2 ≤ speed se s a := by
  have z := Join.mask_element (f:=fun b : Ball V => b.2)
    (m:=fun b => decide (s.rep b=s.rep a)) (fun _ x => Rat.le_of_lt (e.positive _ x))
    m (by simp)
  refine Rat.le_trans z ?_
  unfold Join.bill speed area
  apply sumOn_mono
  intro b _
  simp only [Join.chooseOn,decide_eq_true_eq];exact Rat.le_refl

theorem Basis.speed_pos (e : Basis pool se) (s : Stage V) (m : a ∈ se) : 0<speed se s a :=
  by have := e.positive _ m;have := e.lower s m;grind

theorem Basis.upper (e : Basis pool se) (s : Stage V) (a : Ball V) : speed se s a ≤ mass se := by
  unfold speed area mass;apply sumOn_mono
  intro b m;split
  · exact Rat.le_refl
  · exact Rat.le_of_lt (e.positive _ m)

theorem Basis.initial (e : Basis pool se) (d : Space V) : Valid d se (start V) := by
  refine ⟨by rw [start];grind,fun _ _ => Rat.le_refl,fun _ m => m,fun _ _ => rfl,?_⟩
  intro a m b _ eq
  change a=b at eq;subst b
  have pos := e.speed_pos (start V) m
  change 0+d.d a.1 a.1+0 ≤ (2*1-1)*speed se (start V) a
  rw [d.diag];grind

structure Later (se : List (Ball V)) (s t : Stage V) : Prop where
  time : s.time ≤ t.time
  carry : ∀ a ∈ se, ∀ b ∈ se, s.rep a=s.rep b → t.rep a=t.rep b
  roots : ∀ a ∈ se, t.rep a=a → s.rep a=a
  rate : ∀ a ∈ se, speed se s a ≤ speed se t a
  travel : ∀ a ∈ se, s.rad a+(t.time-s.time)*speed se s a ≤ t.rad a

theorem Later.refl (se : List (Ball V)) (s : Stage V) : Later se s s :=
  ⟨Rat.le_refl,fun _ _ _ _ h => h,fun _ _ h => h,fun _ _ => Rat.le_refl,
    fun _ _ => by grind⟩

theorem Later.trans (h : Later se s t) (k : Later se t u) : Later se s u := by
  refine ⟨Rat.le_trans h.time k.time,fun a p b q r => k.carry a p b q (h.carry a p b q r),
    fun i m e => h.roots i m (k.roots _ m e),fun i m => Rat.le_trans (h.rate i m) (k.rate i m),?_⟩
  intro i m
  have l := Rat.mul_le_mul_of_nonneg_left (h.rate i m)
    (by have := k.time;grind : 0 ≤ u.time-t.time)
  have p := h.travel i m;have q := k.travel i m;grind

theorem Later.rad (h : Later se s t) (e : Basis pool se) (m : a ∈ se) :
    s.rad a ≤ t.rad a := by
  have q := Rat.mul_nonneg (by have := h.time;grind : 0 ≤ t.time-s.time)
    (Rat.le_of_lt (e.speed_pos s m))
  have := h.travel a m;grind

end OnlineRTSP.Geo
