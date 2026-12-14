import RealT4.Balance

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered

def pool (g : Grid) (a : Axis) (c x : Pt) (f : Bool) (t : ℝ) :=
  (square (side g)).filter (bridge g a c x f t)
def gapTest (g : Grid) (a : Axis) (c x : Pt) (f : Bool) (t : ℝ) :=
  selectTest (side g) (pool g a c x f t) 0
def gapIndex (h : ℕ) (g : Grid) (a : Axis) (c x : Pt) (f : Bool) (t : ℝ) :=
  Search.seek h (area g) (gapTest g a c x f t)
def move (h : ℕ) (g : Grid) (a : Axis) (c x : Pt) (f : Bool) (t : ℝ) : Mark :=
  let i := gapIndex h g a c x f t
  if i<area g then actual (locate (side g) i) else ghost x f t

variable {g : Grid} {a : Axis} {r : Window} {c x y : Pt} {t : ℝ} {f : Bool} {h : ℕ}

theorem gap_choice (cap : area g < 2^h) (a : Axis) (c x : Pt) (f : Bool) (t : ℝ) :
    (noBridge g a c x f t ∧ move h g a c x f t=ghost x f t) ∨
    (∃ y, fine (side g) y ∧ bridge g a c x f t y=true ∧ move h g a c x f t=actual y) := by
  let l := pool g a c x f t
  let j := gapIndex h g a c x f t
  have hlo : ∀ y ∈ l, fine (side g) y :=
    fun _ hy => square_mem.mp (List.mem_filter.mp hy).1
  by_cases he : l=[]
  · have h₀ : noBridge g a c x f t := by
      intro y hy
      exact Bool.eq_false_iff.mpr (fun hv =>
        have hy' : y∈l := List.mem_filter.mpr ⟨square_mem.mpr hy,hv⟩
        by rw [he] at hy';contradiction)
    have hj : j=area g := by
      apply Search.satisfies cap _ le_rfl
      intro i hi
      change selectTest (side g) l 0 (Nat.min (i+1) (area g))=true ↔ _
      simp [he,selectTest,upto,hi]
    exact Or.inl ⟨h₀,by simp only [move,show gapIndex h g a c x f t=area g from hj,
      lt_self_iff_false,ite_false]⟩
  · have hs := List.length_pos_iff.mpr he
    have hk : locate (side g) j ∈ l :=
      (selected_ok cap ((square_nd _).filter _) hlo hs).1
    have hend : j < area g := by
      have hv := toOrdinal (hlo _ hk)
      rw [locateRound] at hv
      exact hv
    exact Or.inr ⟨_,hlo _ hk,(List.mem_filter.mp hk).2,ite_eq_left hend⟩

theorem bridge_bounds (v : Valid g a c) (hx : fine (side g) x) (hy : fine (side g) y)
    (he : bridge g a c x f t y = true) :
    sign f (value g c x)+2*t ≤ sign f (value g c y) ∧
    sign f (value g c y) ≤ sign f (value g c x)+16*t := by
  obtain ⟨hs,hl,hu⟩ := bridge_iff.mp he
  have hb := (v.law hx hy).2.1
  have ho := v.dist_le hx hy hu
  unfold beyond at hs
  cases f
  · simp [sign] at hs ⊢
    rw [abs_of_nonpos (by linarith : value g c y-value g c x ≤ 0)] at hb
    constructor <;> linarith
  · simp [sign] at hs ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ value g c y-value g c x)] at hb
    constructor <;> linarith

/-- A usable, charged split. The last property rules out a false hit at
a virtual boundary even if the requested value equals that boundary. -/
structure Split (g : Grid) (a : Axis) (r : Window) (e : Mark) : Prop where
  good : Certified g a r.1 e
  both : balanced g r (coordinate g r.1 e)
  origin : e.2.1.1=false → coordinate g r.1 e=val g r e.1
  gap : e.2.1.1=true → ∀ y, fine (side g) y → val g r y ≠ coordinate g r.1 e

theorem split_actual (hx : fine (side g) x) (a : Axis) (h : balanced g r (val g r x)) :
    Split g a r (actual x) :=
  ⟨cert_real a _ hx,h,fun _ => rfl,fun he => by contradiction⟩

theorem split_move (v : OK g a r) (s : Selected g a r t) (cap : area g<2^h)
    (hx : x ∈ members g r) (hd : count g r ≤ 65536*degree g a r t x)
    (far : long (count g r) (tail g r f (val g r x))) :
    Split g a r (move h g a r.1 x f t) := by
  have ht : 0 < t := lt_of_le_of_ne s.scale_nonneg (by
    intro he; rw [←he] at hd; exact mass_at_zero v hx hd f far)
  rcases gap_choice cap a r.1 x f t with ⟨none,e⟩|⟨y,hy,he,e⟩
  · rw [e]
    refine ⟨cert_fake v.geom (within hx) ht none,?_,fun ha => by contradiction,?_⟩
    · rw [fake_val]
      apply alternative v s hx hd far
      · cases f <;> simp [toward,sign,val] <;> linarith
      · cases f <;> simp [toward,sign,val] <;> linarith
    · exact fun _ _ hy => ghost_empty v.geom (within hx) hy ht none
  · rw [e]
    obtain ⟨hl,hu⟩ := bridge_bounds v.geom (within hx) hy he
    exact split_actual hy a (alternative v s hx hd far hl hu)

def direction (g : Grid) (r : Window) (x : Pt) :=
  decide (long (count g r) (tail g r true (val g r x)))
def moves (g : Grid) (r : Window) (x : Pt) :=
  direction g r x || decide (long (count g r) (tail g r false (val g r x)))
def splitPoint (h : ℕ) (g : Grid) (a : Axis) (r : Window) (x : Pt) (t : ℝ) :=
  if moves g r x then move h g a r.1 x (direction g r x) t else actual x

theorem split_ok (v : OK g a r) (s : Selected g a r t) (cap : area g < 2^h) :
    Split g a r (splitPoint h g a r (heavy h g a r t) t) := by
  let x := heavy h g a r t
  obtain ⟨hx,hd⟩ := heavy_ok s cap
  change Split g a r (splitPoint h g a r x t)
  rw [splitPoint]
  split <;> rename_i e
  · apply split_move v s cap hx hd
    change long (count g r) (tail g r (direction g r x) (val g r x))
    cases he : direction g r x with
    | true => exact of_decide_eq_true he
    | false =>
      rw [moves,he,Bool.false_or] at e
      exact of_decide_eq_true e
  · apply split_actual (within hx)
    intro f
    have hn : ¬long (count g r) (tail g r true (val g r x)) ∧
        ¬long (count g r) (tail g r false (val g r x)) := by
      simp only [moves,direction,Bool.or_eq_true,decide_eq_true_eq,not_or] at e
      exact e
    cases f;exact hn.2;exact hn.1

end RealT4.Det
