import RealT4.Geometry

/-! A fixed number of blocks per target. In each transition the southwest
corner comparison removes a row or a column. If the corner is a hit the current
block has already been retained. Completed paths are padded with block (0,0). -/
noncomputable section
namespace RealT4.Board

abbrev Cursor := Pt × List Pt
def active (g : Grid) (s : Pt) := s.1 < blocks g ∧ 0 < s.2
instance (g : Grid) (s : Pt) : Decidable (active g s) :=
  inferInstanceAs (Decidable (s.1 < blocks g ∧ 0 < s.2))

def blockAt (g : Grid) (s : Pt) := if active g s then (s.1,s.2-1) else bot
def cornerPt (g : Grid) : Pt := (side g-1,0)
def corner (g : Grid) (s : Pt) := value g (blockAt g s) (cornerPt g)

def stepPath (g : Grid) (c : ℝ) (s : Pt) : Pt :=
  if active g s then
    if corner g s < c then (s.1+1,s.2) else (s.1,s.2-1)
  else s

def trace (g : Grid) (c : ℝ) : ℕ → Cursor
  | 0 => ((0,blocks g),[])
  | j+1 =>
    let a := trace g c j
    (stepPath g c a.1,blockAt g a.1::a.2)
def path (g : Grid) (c : ℝ) := (trace g c (2*blocks g)).2

theorem prior {g : Grid} {i j k l : ℕ} (hi : i<j) (hk : k < side g) :
    off g i k ≤ off g j l := by
  have he := Nat.mul_le_mul_right (side g) hi
  rw [Nat.succ_mul] at he
  unfold off;omega

variable {g : Grid} {c : ℝ} {u s : Pt}

theorem trace_good (s : OrderedGrid g) (c : ℝ) (j : ℕ) :
    let a := trace g c j
    a.1.1 ≤ blocks g ∧ a.1.2 ≤ blocks g ∧
    (active g a.1 → blocks g-a.1.1+a.1.2+j=2*blocks g) ∧
    (∀ p ∈ a.2, fine (blocks g) p) ∧ a.2.length=j := by
  induction j with
  | zero =>
    simp [trace]
    omega
  | succ j ih =>
    obtain ⟨hi,hj,he,hl,hc⟩ := ih
    let p := (trace g c j).1
    have ho : fine (blocks g) (blockAt g p) := by
      unfold blockAt;split
      · rename_i ha
        exact ⟨ha.1,(Nat.sub_lt ha.2 (by decide)).trans_le hj⟩
      · exact ⟨s.m,s.m⟩
    rw [trace]
    dsimp only
    have hl' : ∀ u ∈ blockAt g p::(trace g c j).2, fine (blocks g) u := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact ho
      · exact hl u h
    refine ⟨?_,?_,?_,hl',by simp [hc]⟩
    · unfold stepPath; split_ifs <;> unfold active at * <;> omega
    · unfold stepPath; split_ifs <;> unfold active at * <;> omega
    · unfold stepPath
      split
      · rename_i ha
        have h := he ha
        have := ha.2
        have := ha.1
        split <;> simp only <;>intro <;>omega
      · simp_all

theorem path_len (s : OrderedGrid g) (c : ℝ) : (path g c).length=2*blocks g :=
  (trace_good s c _).2.2.2.2

theorem path_good (s : OrderedGrid g) (c : ℝ) : ∀ p ∈ path g c, fine (blocks g) p :=
  (trace_good s c _).2.2.2.1

def inside (s u : Pt) := s.1 ≤ u.1 ∧ u.2 < s.2

theorem retained (p : OrderedGrid g) (hu : localHit g c u)
    (ha : active g s) (hi : inside s u) :
    localHit g c (blockAt g s) ∨ inside (stepPath g c s) u := by
  obtain ⟨x,hx,hv⟩ := hu
  obtain ⟨hl,hr⟩ := hi
  have hj := ha.2
  by_cases he : (s.1,s.2-1)=u
  · left
    rw [blockAt,ite_eq_left ha,he]
    exact ⟨x,hx,hv⟩
  rw [stepPath,ite_eq_left ha]
  rcases lt_trichotomy (corner g s) c with ht|ht|ht
  · right
    rw [ite_eq_left ht]
    refine ⟨?_,hr⟩
    change s.1+1 ≤ u.1
    by_contra h
    have hr' : u.2 < s.2-1 := by simp only [Prod.ext_iff] at he;omega
    have a : off g u.1 x.1 ≤ off g s.1 (side g-1) := by
      have := hx.1
      rw [show u.1=s.1 by omega];unfold off;omega
    have b := prior (l:=0) hr' hx.2
    have hv' := add_le_add (p.mono false a) (p.mono true b)
    unfold corner blockAt at ht
    rw [ite_eq_left ha] at ht
    exact (not_lt.mpr hv') (ht.trans_eq hv.symm)
  · exact Or.inl ⟨cornerPt g,⟨p.topBound.1,p.d⟩,ht⟩
  · right
    rw [ite_eq_right (not_lt.mpr ht.le)]
    refine ⟨hl,?_⟩
    change u.2 < s.2-1
    by_contra h
    have hl' : s.1 < u.1 := by simp only [Prod.ext_iff] at he;omega
    have a := prior (l:=x.1) hl' p.topBound.1
    have b : off g (s.2-1) 0 ≤ off g u.2 x.2 := by
      rw [show s.2-1=u.2 by omega];unfold off;omega
    have hv' := add_le_add (p.mono false a) (p.mono true b)
    unfold corner blockAt at ht
    rw [ite_eq_left ha] at ht
    exact (not_lt.mpr hv') (hv.trans_lt ht)

theorem path_covers (p : OrderedGrid g) (hf : fine (blocks g) u) (hu : localHit g c u) :
    ∃ v ∈ path g c, localHit g c v := by
  have inv : ∀ j, (∃ v ∈ (trace g c j).2, localHit g c v) ∨ inside (trace g c j).1 u := by
    intro j
    induction j with
    | zero => exact Or.inr ⟨Nat.zero_le _,hf.2⟩
    | succ j ih =>
      rw [trace]
      dsimp only
      rcases ih with ⟨v,hv,ht⟩|hs
      · exact Or.inl ⟨v,List.mem_cons_of_mem _ hv,ht⟩
      · have ha : active g (trace g c j).1 := ⟨hs.1.trans_lt hf.1,(Nat.zero_le _).trans_lt hs.2⟩
        rcases retained p hu ha hs with he|hr
        · exact Or.inl ⟨_,List.mem_cons_self,he⟩
        · exact Or.inr hr
  rcases inv (2*blocks g) with he|hr
  · exact he
  · have ha : active g (trace g c (2*blocks g)).1 :=
      ⟨hr.1.trans_lt hf.1,(Nat.zero_le _).trans_lt hr.2⟩
    have hh := (trace_good p _ _).2.2.1 ha
    have hp := ha.2
    omega

end RealT4.Board
