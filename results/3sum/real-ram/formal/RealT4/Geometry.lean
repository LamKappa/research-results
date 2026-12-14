import RealT4.Cleanup

noncomputable section
namespace RealT4.Board
open RealT4.Circuit RealT4.Ordered

/-- The mathematical input lists carry their original indices. No assumption
of distinct values, disjoint lists or distinct summands. -/
abbrev Instance := Block × Block × Block
def A (x : Instance) := x.1
def B (x : Instance) := x.2.1
def C (x : Instance) := x.2.2
def values (x : Instance) (r : Bool) := if r then B x else A x
def found (x : Instance) (c : ℝ) (p : Pt) :=
  ∃ a ∈ A x, ∃ b ∈ B x, a.2=p.1 ∧ b.2=p.2 ∧ a.1+b.1=c
def possible (x : Instance) (c : ℝ) := ∃ p, found x c p
def localHit (g : Grid) (c : ℝ) (u : Pt) :=
  ∃ p, fine (side g) p ∧ value g u p=c

structure OrderedGrid (g : Grid) : Prop where
  m : 0 < blocks g
  d : 0 < side g
  mono : ∀ (r : Bool) {i j k l : ℕ}, off g i k ≤ off g j l →
    realAt g r i k ≤ realAt g r j l

structure Covers (g : Grid) (x : Instance) : Prop extends OrderedGrid g where
  sound : ∀ r i k, take g r i k ∈ values x r
  full : ∀ r, ∀ a ∈ values x r, ∃ i < blocks g, ∃ k < side g, take g r i k = a

def prepare (h m d : ℕ) (δ : ℝ) (x : Instance) : Grid :=
  ((m,d),δ,vec h (sorted h (A x)),vec h (sorted h (B x)))

theorem axis_prepare (h m d : ℕ) (δ : ℝ) (x : Instance) (r : Bool) :
    axis (prepare h m d δ x) r = vec h (sorted h (values x r)) := by cases r <;> rfl

theorem clamp_lt {n : ℕ} (h : 0 < n) (i : ℕ) : clamp i n < n := by
  unfold clamp;split <;>omega

theorem clamp_mono (n : ℕ) {i j : ℕ} (he : i ≤ j) : clamp i n ≤ clamp j n := by
  unfold clamp;split_ifs <;>omega

theorem take_eq {h m d : ℕ} {δ : ℝ} {x : Instance} {r : Bool} {i k : ℕ}
    (hp : 0 < (values x r).length) (hh : (values x r).length ≤ 2^h) :
    let l := sorted h (values x r)
    let j := clamp (i*d+k) l.length
    ∃ hj : j < l.length, take (prepare h m d δ x) r i k = l[j] := by
  have he := (stage_perm (values x r) h).length_eq
  have ht := clamp_lt (he.symm ▸ hp) (i*d+k)
  refine ⟨ht,?_⟩
  unfold take access
  rw [axis_prepare]
  exact get_eq (he.le.trans hh) _ ht

theorem covered {h m d : ℕ} {δ : ℝ} {x : Instance}
    (hm : 0 < m) (hd : 0 < d) (hp : ∀ r, 0 < (values x r).length)
    (hh : ∀ r, (values x r).length ≤ 2^h)
    (hs : ∀ r, (values x r).length ≤ m*d) :
    Covers (prepare h m d δ x) x := by
  refine ⟨⟨hm,hd,?_⟩,?_,?_⟩
  · intro r i j k l he
    obtain ⟨ha,ea⟩ := take_eq (m:=m) (δ:=δ) (d:=d) (i:=i) (k:=k) (hp r) (hh r)
    obtain ⟨hb,eb⟩ := take_eq (m:=m) (δ:=δ) (d:=d) (i:=j) (k:=l) (hp r) (hh r)
    unfold realAt
    rw [ea,eb]
    exact sorted_mono (sorted_ok (hh r)) ha hb (clamp_mono _ he)
  · intro r i k
    obtain ⟨hi,e⟩ := take_eq (m:=m) (δ:=δ) (d:=d) (i:=i) (k:=k) (hp r) (hh r)
    rw [e]
    exact (stage_perm _ _).subset (List.getElem_mem hi)
  · intro r a ha
    have hperm := stage_perm (values x r) h
    obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mpr ha)
    have hj' := hj.trans_le (hperm.length_eq.le.trans (hs r))
    refine ⟨j/d,(Nat.div_lt_iff_lt_mul hd).mpr hj',j%d,Nat.mod_lt _ hd,?_⟩
    unfold take access
    rw [axis_prepare]
    change get (vec h (sorted h (values x r)))
      (clamp (j/d*d+j%d) (sorted h (values x r)).length) _ = _
    rw [Nat.mul_comm (j/d),Nat.div_add_mod,clamp,ite_eq_left hj,
      get_eq (hperm.length_eq.le.trans (hh r)) _ hj,ej]

variable {g : Grid} {x : Instance} {c : ℝ} {u p : Pt}

theorem Covers.actual (s : Covers g x) (he : value g u p=c) :
    found x c (witness g u p) :=
  ⟨_,s.sound false u.1 p.1,_,s.sound true u.2 p.2,rfl,rfl,he⟩

theorem Covers.locate (s : Covers g x) (he : possible x c) :
    ∃ u, fine (blocks g) u ∧ localHit g c u := by
  obtain ⟨_,a,ha,b,hb,_,_,h⟩ := he
  obtain ⟨i,hi,k,hk,rfl⟩ := s.full false a ha
  obtain ⟨j,hj,l,hl,rfl⟩ := s.full true b hb
  exact ⟨(i,j),⟨hi,hj⟩,(k,l),⟨hk,hl⟩,h⟩

def bot : Pt := (0,0)
def top (g : Grid) : Pt := (side g-1,side g-1)

theorem OrderedGrid.bottom (s : OrderedGrid g) : fine (side g) bot := ⟨s.d,s.d⟩
theorem OrderedGrid.topBound (s : OrderedGrid g) : fine (side g) (top g) := by
  have := s.d;exact ⟨Nat.sub_lt this (by decide),Nat.sub_lt this (by decide)⟩

theorem OrderedGrid.extreme (s : OrderedGrid g) (u : Pt) (hp : fine (side g) p) :
    value g u bot ≤ value g u p ∧ value g u p ≤ value g u (top g) := by
  have ha := hp.1
  have hb := hp.2
  unfold value
  exact ⟨add_le_add (s.mono false (by simp [off,bot])) (s.mono true (by simp [off,bot])),
    add_le_add (s.mono false (by simp [off,top];omega)) (s.mono true (by simp [off,top];omega))⟩

end RealT4.Board
