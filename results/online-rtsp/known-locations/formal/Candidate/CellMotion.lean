import Candidate.Growth
namespace OnlineRTSP.Geo
open Network

variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}


def inflate (se : List (Ball V)) (s : Stage V) (δ : Rat) : Stage V :=
  ⟨s.time+δ, fun i => s.rad i+δ*speed se s i,s.rep⟩

def absorb (s : Stage V) (a b : Ball V) : Stage V :=
  {s with rep:=fun u => if s.rep u=s.rep b then s.rep a else s.rep u}

theorem shift (e : s.rep a=s.rep b) : speed se s a=speed se s b := by rw [speed,speed,e]

theorem inflate_after (se : List (Ball V)) (s : Stage V) (p : 0 ≤ δ) :
    Later se s (inflate se s δ) := by
  refine ⟨by simp only [inflate];grind,fun _ _ _ _ h => h,fun _ _ h => h,fun _ _ => Rat.le_refl,?_⟩
  intro i _;simp only [inflate];grind

theorem Valid.inflate (h : Valid d se s) (e : Basis pool se) (p : 0≤δ) :
    Valid d se (Geo.inflate se s δ) := by
  have later := inflate_after se s p
  refine ⟨Rat.le_trans h.time later.time,
    fun _ m => Rat.le_trans (h.nonneg _ m) (later.rad e m),h.member,h.fixed,?_⟩
  intro i m j n same
  change s.rep i=s.rep j at same
  have k := h.bound i m j n same
  change s.rad i+δ*speed se s i + d.d i.1 j.1 + (s.rad j+δ*speed se s j) ≤
      (2*(s.time+δ)-1)*speed se s i
  rw [←shift (se:=se) same];grind

theorem speed_grows (e : Basis pool se) (s : Stage V) (a b i : Ball V) :
    speed se s i ≤ speed se (absorb s a b) i := by
  unfold speed area
  apply sumOn_mono;intro j m
  have z := e.positive j m
  simp only [absorb];grind

theorem united (ne : s.rep a≠s.rep b) :
    speed se (absorb s a b) a=speed se s a+speed se s b := by
  unfold speed area
  rw [←sumOn_add]
  apply sumOn_congr
  intro j _;simp only [absorb];grind

theorem absorb_after (h : Valid d se s) (e : Basis pool se) (a b : Ball V) (m : a ∈ se) :
    Later se s (absorb s a b) := by
  refine ⟨Rat.le_refl,?_,?_,fun i _ => speed_grows e s a b i,?_⟩
  · intro i _ j _ eq;simp only [absorb,eq]
  · intro i _ eq
    have v := h.fixed a m
    simp only [absorb] at eq;grind
  · intro i _;simp only [absorb];grind

omit [DecidableEq V] in
theorem contact_chain (d : Space V) (s : Stage V) (a b i j : Ball V)
    (join : d.d a.1 b.1 ≤ s.rad a+s.rad b) :
    s.rad i+d.d i.1 j.1+s.rad j ≤
      (s.rad i+d.d i.1 a.1+s.rad a)+(s.rad b+d.d b.1 j.1+s.rad j) := by
  have t := d.tri i.1 a.1 j.1
  have u := d.tri a.1 b.1 j.1
  grind

theorem Valid.absorb (h : Valid d se s) (e : Basis pool se)
    (ma : a ∈ se) (mb : b ∈ se) (ne : s.rep a≠s.rep b)
    (contact : d.d a.1 b.1 ≤ s.rad a+s.rad b) :
    Valid d se (Geo.absorb s a b) := by
  have new := absorb_after h e a b ma
  refine ⟨h.time,h.nonneg,?_,?_,?_⟩
  · intro i m;simp only [Geo.absorb];split
    · exact h.member _ ma
    · exact h.member _ m
  · intro i m
    have := h.fixed a ma;have := h.fixed i m
    simp only [Geo.absorb];grind
  · intro i m j n eq
    change s.rad i+d.d i.1 j.1+s.rad j ≤ (2*s.time-1)*speed se (Geo.absorb s a b) i
    by_cases z : s.rep i=s.rep j
    · exact Rat.le_trans (h.bound i m j n z)
        (Rat.mul_le_mul_of_nonneg_left (new.rate _ m) (by have := h.time;grind))
    · have entries : (s.rep i=s.rep a ∧ s.rep j=s.rep b) ∨
          (s.rep i=s.rep b ∧ s.rep j=s.rep a) := by
        simp only [Geo.absorb] at eq;grind
      have total : speed se (Geo.absorb s a b) i=speed se s a+speed se s b := by
        have tmp : (Geo.absorb s a b).rep i=(Geo.absorb s a b).rep a := by
          simp only [Geo.absorb];grind
        exact (shift tmp).trans (united ne)
      have cross (x y : Ball V) (p : x ∈ se) (q : y ∈ se) (left : s.rep x=s.rep a)
          (right : s.rep y=s.rep b) :
          s.rad x+d.d x.1 y.1+s.rad y ≤ (2*s.time-1)*(speed se s a+speed se s b) := by
        have p1 := h.bound x p a ma left
        have p2 := h.bound b mb y q right.symm
        rw [shift left] at p1
        have u := contact_chain d s a b x y contact
        grind
      rw [total]
      rcases entries with ⟨r,q⟩|⟨r,q⟩
      · exact cross i j m n r q
      · have := cross j i n m q r
        rw [d.symm i.1 j.1];grind

end OnlineRTSP.Geo
