import RP.SF165.Supply.Totals

/-! Fixed public band parameters and residue windows. The diameter and
precision are the new C21 constants, independent of the graph. -/

/- Dial -/
namespace R65.Supply.Sale.Bucket
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device)
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {D₀ k m n : ℕ}


@[irreducible] def shifts (_ : Unit := ()) : ℕ := 100*Grades.visits*Grades.width
theorem shifts_pos : 0 < shifts := by
  unfold shifts
  exact Nat.mul_pos (Nat.mul_pos (by decide) Grades.positive) Grades.width_pos
theorem shifts_Q : (shifts:ℚ)*prec=1 := by
  unfold shifts
  push_cast
  change 100*(Grades.visits:ℚ)*packSize*prec=1
  rw [show 100*(Grades.visits:ℚ)*packSize*prec=Grades.visits*(100*prec*packSize) by ring,prec_eq,Grades.sweep_mass]
theorem eps_strict : 0 < prec := prec_pos

/-- Keep the two large finite state counts as fields when reconstructing the path.
No table expansion is required in an equality between actions. -/
structure Slots (a : Gauge) (v : ℚ) where
  size : ℕ
  len : ℕ
  count : v^(2*shifts+1)*a.density ≤ (size:ℚ)
  ready : 2*a.radius*(v^(2*shifts+1))/prec ≤ (len:ℚ)

def fill (a : Gauge) (v : ℚ) : Slots a v where
  size := ⌈v^(2*shifts+1)*a.density⌉₊
  len := ⌈2*a.radius*(v^(2*shifts+1))/prec⌉₊
  count := Nat.le_ceil _
  ready := Nat.le_ceil _

/-- All geometric and price scales are independent of the input size. -/
structure Dial where
  lamp : Gauge
  gap : ℚ
  sizes : Slots lamp gap
  separation : 10 ≤ gap
  next : 16*lamp.radius ≤ prec*gap
  reserve : 88*packSize*lamp.error ≤ prec*gap
  enters : lamp.D*lamp.walk ≤ gap
  redirect : lamp.walk*((lamp.N:ℚ)+1)*2 ≤ prec*gap

def gap (C : Dial) := C.gap
theorem gap_parts (C : Dial) : 2 ≤ gap C ∧ 10 ≤ gap C :=
  ⟨le_trans (by norm_num) C.separation,C.separation⟩
theorem gap_big (C : Dial) : 1 ≤ gap C := le_trans (by norm_num) C.separation
theorem gap_pos (C : Dial) : 0 < gap C := zero_lt_one.trans_le (gap_big _)
def frac (C : Dial) : ℚ := 1/gap C
theorem frac_bounds (C : Dial) : 0 < frac C ∧ frac C ≤ 1/2 :=
  ⟨one_div_pos.mpr (gap_pos _),one_div_le_one_div_of_le (by norm_num) (gap_parts _).1⟩
theorem frac_times (C : Dial) {x y : ℚ} (h : gap C*x ≤ y) : x ≤ frac C*y := by
  rw [frac,one_div,inv_mul_eq_div]
  exact (le_div_iff₀' (gap_pos _)).mpr h

theorem multiply (C : Dial) {x y : ℚ} (h : x ≤ y*gap C) : x*frac C ≤ y := by
  rw [frac,one_div,←div_eq_mul_inv]
  exact (div_le_iff₀ (gap_pos _)).mpr h

def toDial (a : Gauge) : Dial where
  lamp := a
  gap := 10+16*a.radius/prec+88*packSize*a.error/prec+a.D*a.walk+a.walk*((a.N:ℚ)+1)*2/prec
  sizes := fill _ _
  separation := by
    have := a.D_pos;have := a.walk_pos;have := a.radius_pos;have := a.error_pos;have := eps_strict;have := pack_pos
    exact le_trans (le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity)))
      (le_add_of_nonneg_right (by positivity))
  next := by
    have := a.D_pos;have := a.walk_pos;have := a.error_pos;have := eps_strict;have := pack_pos
    exact (div_le_iff₀' eps_strict).mp <| le_trans
      ((le_add_of_nonneg_left (by norm_num : (0:ℚ)≤10)).trans (le_add_of_nonneg_right (by positivity)))
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  reserve := by
    have := a.D_pos;have := a.walk_pos;have := a.radius_pos;have := eps_strict;have := pack_pos
    exact (div_le_iff₀' eps_strict).mp ((le_add_of_nonneg_left (by positivity)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))))
  enters := by
    have := a.radius_pos;have := a.walk_pos;have := a.error_pos;have := eps_strict;have := pack_pos
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  redirect := by
    have := a.D_pos;have := a.walk_pos;have := a.radius_pos;have := a.error_pos;have := eps_strict;have := pack_pos
    exact (div_le_iff₀' eps_strict).mp (le_add_of_nonneg_left (by positivity))

end
end R65.Supply.Sale.Bucket

/- PublicLayers -/
/-! The high-side nonempty-layer construction, parameterized by the
spacing required by the lower-side price and incidence equations. -/
namespace R65.Supply.Sale.Bucket
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device)
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {D₀ k m n : ℕ} {C : Dial}


structure Scale (C : Dial) (p : V → ℚ) (S : Finset V) (j : V → ℕ) : Prop where
  pos : ∀ v ∈ S, 0 < p v
  order : ∀ v ∈ S, ∀ w ∈ S, j v < j w → p v ≤ p w
  one : ∀ v ∈ S, ∀ w ∈ S, j v = j w → p v ≤ (gap C) * p w
  two : ∀ v ∈ S, ∀ w ∈ S, j v + 2 ≤ j w → (gap C) * p v ≤ p w

omit [DecidableEq V] in
theorem Scale.sub {j : V → ℕ} (h : Scale C p S j) (hs : T ⊆ S) : Scale C p T j :=
  ⟨fun _ hv => h.pos _ (hs hv),
   fun _ hv _ hw => h.order _ (hs hv) _ (hs hw),
   fun _ hv _ hw => h.one _ (hs hv) _ (hs hw),
   fun _ hv _ hw => h.two _ (hs hv) _ (hs hw)⟩

end
end R65.Supply.Sale.Bucket

/- PublicSpacing -/
namespace R65.Supply.Sale.Bucket
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device)
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {D₀ k m n : ℕ} {C : Dial}
def Separate (C : Dial) (p : V → ℚ) (S : Finset V) :=
  ∃ A ⊂ S, A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ S \ A, (gap C) * p x ≤ p y

theorem adjacent (hs : ¬Separate C p S) (hx : x ∈ S) (hy : y ∈ S)
    (h1 : j x < n) (h2 : n ≤ j y) :
    ∃ v ∈ S, ∃ w ∈ S, j v < n ∧ n ≤ j w ∧ p w < (gap C) * p v := by
  let A := S.filter fun v => j v < n
  have hA : A ⊂ S := ⟨filter_subset _ _,fun h => (Nat.not_lt_of_le h2) (mem_filter.mp (h hy)).2⟩
  have hn : ¬∀ v ∈ A, ∀ w ∈ S \ A, (gap C)*p v ≤ p w :=
    fun h => hs ⟨A,hA,⟨x,mem_filter.mpr ⟨hx,h1⟩⟩,h⟩
  push Not at hn
  obtain ⟨v,hv,w,hw,he⟩ := hn
  obtain ⟨hw',hne⟩ := mem_sdiff.mp hw
  exact ⟨v,hA.1 hv,w,hw',(mem_filter.mp hv).2,
    Nat.le_of_not_gt (fun h => hne (mem_filter.mpr ⟨hw',h⟩)),he⟩

theorem no_gap_length (h : Scale C p S j) (hs : ¬ Separate C p S)
    (hm : m < D₀) (hf : ∀ v ∈ S, j v % D₀ ≠ m) (hx : x ∈ S) (hy : y ∈ S) :
    j y < j x + D₀ := by
  obtain ⟨n,h1,h2,he⟩ := R67.Net.Band.residue (j x) m D₀ hm
  by_contra! h'
  have hx' : j x < n := lt_of_le_of_ne h1 (fun eq => hf _ hx (eq.symm ▸ he))
  obtain ⟨v,hv,w,hw,ha,hb,hc⟩ := adjacent hs hx hy hx' (by omega)
  have hn : n < j w := lt_of_le_of_ne hb (fun eq => hf _ hw (eq ▸ he))
  exact hc.not_ge (h.two _ hv _ hw (by omega))

theorem no_gap_value (h : Scale C p S j) (hs : ¬ Separate C p S) (hx : x ∈ S)
    (n : ℕ) (hy : y ∈ S) (hn : j y ≤ j x+n) :
    p y ≤ (gap C) ^ (2*n+1) * p x := by
  induction n generalizing y with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,pow_one] at *
    rcases lt_or_eq_of_le hn with h1|h1
    · exact (h.order _ hy _ hx h1).trans (le_mul_of_one_le_left (h.pos _ hx).le (gap_big C))
    exact h.one _ hy _ hx h1
  | succ n ih =>
    have hmono : (gap C) ^ (2*n+1) * p x ≤ (gap C) ^ (2*(n+1)+1) * p x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (gap_big C) (by omega)) (h.pos _ hx).le
    by_cases hle : j y ≤ j x+n
    · exact (ih hy hle).trans hmono
    obtain ⟨v,hv,w,hw,hv',hw',he⟩ :=
      adjacent (j:=j) (n:=j y) hs hx hy (by omega) le_rfl
    have h1 : p y ≤ (gap C) * p w := by
      rcases lt_or_eq_of_le hw' with h'|h'
      · exact (h.order _ hy _ hw h').trans (le_mul_of_one_le_left (h.pos _ hw).le (gap_big C))
      exact h.one _ hy _ hw h'
    have h2 := ih hv (by omega)
    calc
      _ ≤ (gap C) * ((gap C) * ((gap C)^(2*n+1) * p x)) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (he.le.trans (mul_le_mul_of_nonneg_left h2 (gap_pos C).le)) (gap_pos C).le)
      _ = _ := by rw [show 2*(n+1)+1 = 2*n+1+2 by omega,pow_add]; ring

theorem cluster_bound (h : Scale C p S j) (hs : ¬ Separate C p S)
    (hm : m < D₀) (hf : ∀ v ∈ S, j v % D₀ ≠ m) (hx : x ∈ S) :
    peak p S ≤ (gap C) ^ (2*D₀+1) * p x := by
  apply peak_le (mul_nonneg (pow_nonneg (gap_pos C).le _) (h.pos _ hx).le)
  intro v hv
  exact no_gap_value h hs hx D₀ hv (no_gap_length h hs hm hf hx hv).le



end
end R65.Supply.Sale.Bucket

/- PublicBands -/
namespace R65.Supply.Sale.Bucket
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device)
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {D₀ k m n : ℕ} {C : Dial}


def Far (C : Dial) (p : V → ℚ) (L H : Finset V) :=
  Disjoint L H ∧ ∀ x ∈ L, ∀ y ∈ H, (gap C)*p x ≤ p y

omit [DecidableEq V] in
theorem Far.price (h : Far C p L H) (hp : ∀ v ∈ H, 0 < p v) (hy : y ∈ H) :
    (gap C) * peak p L ≤ p y := by
  have hcap : peak p L ≤ p y/(gap C) :=
    peak_le (div_nonneg (hp _ hy).le (gap_pos C).le) (fun v hv =>
      (le_div_iff₀ (gap_pos C)).mpr (by rw [mul_comm]; exact h.2 _ hv _ hy))
  rw [mul_comm]
  exact (le_div_iff₀ (gap_pos C)).mp hcap


def ratio (C : Dial) := gap C ^ (2*shifts+1)
theorem ratio_pos (C : Dial) : 0 < ratio C := pow_pos (gap_pos _) _

structure Stride (C : Dial) (p : V → ℚ) (L H : Finset V) : Prop where
  dist : Far C p L H
  pos : ∀ v ∈ H, 0 < p v
  within : ∀ v ∈ H, peak p H ≤ ratio C * p v

end
end R65.Supply.Sale.Bucket

/- PortDivide -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device)
open Finset Bucket
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H A : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {k m n : ℕ} {C : Dial}

/-- Every nontrivial separator on a strictly positive band is a prefix
in actual price order. -/
def lower (p : V → ℚ) (S : Finset V) (x : V) := S.filter fun y => p y ≤ p x

def cuts (C : Dial) (p : V → ℚ) (S : Finset V) :=
  (S.image (lower p S)).filter (fun L =>
    L ⊂ S ∧ ∀ v ∈ L, ∀ w ∈ S \ L, (gap C) * p v ≤ p w)

def below (C : Dial) (p : V → ℚ) (S : Finset V) := (cuts C p S).biUnion id

theorem gap_strict (h : 0 < a) : a < (gap C) * a := by
  have hh := mul_le_mul_of_nonneg_right (gap_parts C).1 h.le
  linarith only [hh,h]

theorem contained (hp : ∀ x ∈ S, 0 < p x) (ha : A ⊂ S)
    (he : ∀ x ∈ A, ∀ y ∈ S \ A, (gap C) * p x ≤ p y) : A ⊆ below C p S := by
  intro x hx
  obtain ⟨v,hv,hm⟩ := exists_max_image A p ⟨x,hx⟩
  have h : lower p S v = A := by
    ext y
    constructor
    · intro hy
      obtain ⟨hs,hl⟩ := mem_filter.mp hy
      by_contra hn
      exact (gap_strict (C:=C) (hp _ (ha.1 hv))).not_ge ((he _ hv _ (mem_sdiff.mpr ⟨hs,hn⟩)).trans hl)
    intro hy
    exact mem_filter.mpr ⟨ha.1 hy,hm y hy⟩
  exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_image.mpr ⟨v,ha.1 hv,h⟩,ha,he⟩,hx⟩

theorem lower_subset (p : V → ℚ) (S : Finset V) : below C p S ⊆ S := by
  intro x hx
  obtain ⟨A,ha,h⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp ha).2.1.1 h

theorem strict (C : Dial) (hp : ∀ x ∈ S, 0 < p x) (hn : S.Nonempty) : below C p S ⊂ S := by
  refine ⟨lower_subset (C:=C) _ _,?_⟩
  intro h
  obtain ⟨x,hx,hm⟩ := exists_max_image S p hn
  obtain ⟨A,ha,he⟩ := mem_biUnion.mp (h hx)
  obtain ⟨_,hs,ht⟩ := mem_filter.mp ha
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr hs.2
  exact (gap_strict (C:=C) (hp x hx)).not_ge ((ht _ he _ hy).trans (hm _ (mem_sdiff.mp hy).1))

theorem well_separated (p : V → ℚ) (S : Finset V) :
    Far C p (below C p S) (S \ below C p S) := by
  refine ⟨disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx),?_⟩
  intro x hx y hy
  obtain ⟨A,ha,he⟩ := mem_biUnion.mp hx
  have h1 : y ∉ A := fun h => (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨_,ha,h⟩)
  exact (mem_filter.mp ha).2.2 _ he _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,h1⟩)

theorem indivisible (hp : ∀ x ∈ S, 0 < p x) : ¬Separate C p (S \ below C p S) := by
  rintro ⟨A,hA,hn,hh⟩
  have h1 : below C p S ∪ A ⊂ S := by
    refine ⟨union_subset (lower_subset (C:=C) _ _) (hA.1.trans sdiff_subset),?_⟩
    intro h
    exact hA.2 (fun y hy => (mem_union.mp (h (mem_sdiff.mp hy).1)).resolve_left (mem_sdiff.mp hy).2)
  have h2 (x) (hx : x ∈ below C p S ∪ A) (y) (hy : y ∈ S \ (below C p S ∪ A)) :
      (gap C) * p x ≤ p y := by
    obtain ⟨hy',hny⟩ := mem_sdiff.mp hy
    have h3 : y ∈ S \ below C p S := mem_sdiff.mpr ⟨hy',fun h => hny (mem_union_left _ h)⟩
    rcases mem_union.mp hx with h|h
    · exact (well_separated (C:=C) _ _).2 _ h _ h3
    exact hh _ h _ (mem_sdiff.mpr ⟨h3,fun h => hny (mem_union_right _ h)⟩)
  obtain ⟨x,hx⟩ := hn
  exact (mem_sdiff.mp (hA.1 hx)).2 (contained hp h1 h2 (mem_union_right _ hx))

def labels (C : Dial) (p : V → ℚ) : ℕ → Finset V → V → ℕ
  | 0,_ => fun _ => 0
  | n+1,S => if ht : S.Nonempty then
      let vmin := (S.image p).min' (ht.image p)
      let B := S.filter fun v => p v ≤ (gap C)*vmin
      let l := labels C p n (S \ B)
      fun v => if v ∈ B then 0 else l v + 1
    else fun _ => 0

theorem labels_ok (C : Dial) (hp : ∀ v ∈ S, 0 < p v) (hn : S.card ≤ n) :
    let j := labels C p n S
    Scale C p S j ∧ (∀ v ∈ S, j v < S.card) ∧
    (∀ v ∈ S, 0 < j v → ∃ w ∈ S, (gap C) * p w ≤ p v) := by
  induction n generalizing S with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [he]
    exact ⟨⟨by simp,by simp,by simp,by simp⟩,by simp⟩
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn'
    · exact ⟨⟨hp,by simp,by simp,by simp⟩,by simp⟩
    obtain ⟨x,hx,hmin⟩ := exists_min_image S p hn'
    let T := S.filter fun v => p v ≤ (gap C)*p x
    let R := S \ T
    have hT : x ∈ T := mem_filter.mpr ⟨hx,le_mul_of_one_le_left (hp _ hx).le (gap_big C)⟩
    have he : R ⊂ S := sdiff_ssubset (filter_subset _ _) ⟨x,hT⟩
    let l := labels C p n R
    obtain ⟨hL,h1,h2⟩ := ih (S:=R) (fun v hv => hp v (he.1 hv))
      (Nat.le_of_lt_succ ((card_lt_card he).trans_le hn))
    change Scale C p R l at hL
    change ∀ v ∈ R, l v < R.card at h1
    change ∀ v ∈ R, 0 < l v → ∃ w ∈ R, (gap C) * p w ≤ p v at h2
    let j v := if v ∈ T then 0 else l v + 1
    have hm : (S.image p).min' (hn'.image p) = p x := by
      refine le_antisymm (min'_le _ _ (mem_image_of_mem p hx)) (le_min' _ _ _ ?_)
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact hmin _ hv
    rw [show labels C p (n+1) S = j by rw [labels,dite_eq_left hn'];simp only [hm];rfl]
    have d0 (v) (hv : v ∈ S) :
        (j v = 0 ∧ p v ≤ (gap C)*p x) ∨
        (v ∈ R ∧ j v = l v + 1 ∧ (gap C)*p x < p v) := by
      by_cases h : v ∈ T
      · exact Or.inl ⟨ite_eq_left h,(mem_filter.mp h).2⟩
      · exact Or.inr ⟨mem_sdiff.mpr ⟨hv,h⟩,ite_eq_right h,lt_of_not_ge
          (fun hz => h (mem_filter.mpr ⟨hv,hz⟩))⟩
    refine ⟨⟨hp,?_,?_,?_⟩,?_,?_⟩
    · intro v hv w hw h
      rcases d0 v hv with ⟨a,b⟩|⟨hR,a,b⟩ <;> rcases d0 w hw with ⟨c,d⟩|⟨hB,c,d⟩
      · omega
      · exact b.trans d.le
      · omega
      · exact hL.order _ hR _ hB (by omega)
    · intro v hv w hw h
      rcases d0 v hv with ⟨a,b⟩|⟨hR,a,b⟩ <;> rcases d0 w hw with ⟨c,d⟩|⟨hB,c,d⟩
      · exact b.trans (mul_le_mul_of_nonneg_left (hmin _ hw) (gap_pos C).le)
      · omega
      · omega
      · exact hL.one _ hR _ hB (by omega)
    · intro v hv w hw h
      rcases d0 v hv with ⟨a,b⟩|⟨hR,a,b⟩ <;> rcases d0 w hw with ⟨c,d⟩|⟨hB,c,d⟩
      · omega
      · obtain ⟨u,hu,hu'⟩ := h2 _ hB (by omega)
        have hl' : (gap C)*p x < p u := lt_of_not_ge
          (fun hz => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨he.1 hu,hz⟩))
        exact (mul_le_mul_of_nonneg_left (b.trans hl'.le) (gap_pos C).le).trans hu'
      · omega
      · exact hL.two _ hR _ hB (by omega)
    · intro v hv
      have hlt := card_lt_card he
      rcases d0 v hv with ⟨a,_⟩|⟨hR,a,_⟩
      · omega
      · have := h1 _ hR; omega
    · intro v hv h
      rcases d0 v hv with ⟨a,_⟩|⟨_,a,b⟩
      · omega
      · exact ⟨x,hx,b.le⟩



end
end R65.Supply.Sale.Dispatch

/- BandParameters -/
namespace R65.Supply.Sale.Bucket
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device)
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {D₀ k m n : ℕ}


variable {C : Dial}
def top (C : Dial) (p : V → ℚ) (L : Finset V) := 4*(C.lamp.radius*peak p L)
def space (C : Dial) := C.sizes.size
def lengthBound (C : Dial) := 4*(space C*Grades.width)+1
def window (C : Dial) := C.sizes.len

omit [DecidableEq V] in
theorem top_nn (C : Dial) (p : V → ℚ) (L : Finset V) : 0 ≤ top C p L :=
  mul_nonneg (by norm_num) (mul_nonneg C.lamp.radius_pos.le (peak_nn _ _))

theorem enough_space (C : Dial) : ratio C*C.lamp.density ≤ space C :=
  C.sizes.count

namespace Stride
variable (h : Stride C p L H)
include h

omit [DecidableEq V] in
theorem levy (hy : y ∈ H) : 4*top C p L ≤ allowanceRate p y := by
  have h1 : 16*C.lamp.radius ≤ prec*gap C := C.next
  have h2 := h.dist.price h.pos hy
  unfold top allowanceRate
  linarith only [mul_le_mul_of_nonneg_right h1 (peak_nn p L),
    mul_le_mul_of_nonneg_left h2 eps_strict.le]

omit [DecidableEq V] in
theorem cap_pos (hh : H.Nonempty) : 0 < peak p H := by
  obtain ⟨y,hy⟩ := hh
  exact (h.pos _ hy).trans_le (le_peak _ hy)

omit [DecidableEq V] in
theorem gap_price (hh : H.Nonempty) : 10*peak p L ≤ peak p H := by
  obtain ⟨y,hy⟩ := hh
  exact (mul_le_mul_of_nonneg_right (gap_parts C).2 (peak_nn _ _)).trans
    ((h.dist.price h.pos hy).trans (le_peak _ hy))

omit [DecidableEq V] in
theorem strict_price (hh : H.Nonempty) : peak p L < peak p H := by
  linarith only [h.gap_price hh,h.cap_pos hh]

theorem peak_eq (hh : H.Nonempty) : peak p (L ∪ H) = peak p H := by
  apply le_antisymm
  · exact peak_le (peak_nn _ _) (fun i hi =>
      (mem_union.mp hi).elim (fun h' => (le_peak _ h').trans (h.strict_price hh).le)
        (fun h' => le_peak _ h'))
  exact peak_le (peak_nn _ _) (fun _ hi => le_peak _ (mem_union_right _ hi))

theorem top_eq (hh : H.Nonempty) : top C p (L ∪ H) = top C p H := by rw [top,h.peak_eq hh];rfl

omit [DecidableEq V] in
theorem rate (hh : H.Nonempty) : top C p L ≤ 2*(C.lamp.radius*peak p H) := by
  unfold top
  linarith only [mul_le_mul_of_nonneg_left (h.gap_price hh) C.lamp.radius_pos.le,
    mul_nonneg C.lamp.radius_pos.le (peak_nn p L)]
end Stride

theorem window_pay (C : Dial) {z : ℚ} (hz : 0 ≤ z) :
    2*(C.lamp.radius*z) ≤ (window C:ℚ)*(prec*z/ratio C) := by
  have he : 2*C.lamp.radius*ratio C/prec ≤ (window C:ℚ) := C.sizes.ready
  rw [div_le_iff₀ eps_strict] at he
  rw [←mul_div_assoc,le_div_iff₀ (ratio_pos C)]
  linarith only [mul_le_mul_of_nonneg_right he hz]

def layer (h : Stride C p L H) (hh : H.Nonempty) : Level H (allowanceRate p) (top C p L) where
  radius := C.lamp.radius*peak p H
  rent := prec*peak p H/ratio C
  mem := window C
  width := space C
  legs := lengthBound C
  nonnegative := mul_nonneg C.lamp.radius_pos.le (peak_nn _ _)
  gap := h.rate hh
  base := div_nonneg (mul_nonneg eps_strict.le (peak_nn _ _)) (ratio_pos _).le
  full := by
    intro i hi
    rw [div_le_iff₀ (ratio_pos C)]
    unfold allowanceRate
    linarith only [mul_le_mul_of_nonneg_left (h.within i hi) eps_strict.le]
  distance := window_pay C (peak_nn _ _)
  room _ hi := h.levy hi
  positive := Nat.succ_pos _

def primitive {I E D : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq I]
    (g : Net V E D) (a : I → Menu D) (y : I → ℚ) (C : Dial)
    (L S : Finset I) (q : V → V → ℚ) :=
  pieces g a S q (top C y L) (C.lamp.radius*peak y S) (space C) (lengthBound C)

end
end R65.Supply.Sale.Bucket

/- BandsFor -/
namespace R65.Supply.Sale.Bucket
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device)
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {D₀ k m n : ℕ}

variable {C : Dial} {b₀ : V → ℚ} {levels : Finset ℚ}

def higherTags (b₀ p : V → ℚ) (H : Finset V) (i : V) :=
  if i ∈ H then peak p H else b₀ i

structure Shape (C : Dial) (p : V → ℚ) (L : Finset V) (b₀ : V → ℚ)
    (levels : Finset ℚ) : Prop where
  scale : SideScale L p b₀ levels (frac C)
  full : peak id levels=peak p L
  space : ∀ t ∈ levels,10*before levels t ≤ t
  upper : ∀ i ∈ L,b₀ i ≤ ratio C*p i

omit [DecidableEq V] in
theorem initial (C : Dial) (p : V → ℚ) : Shape C p ∅ (fun _ => 0) ∅ :=
  ⟨⟨frac_bounds C,by simp,by simp,by simp,by simp,by simp,by simp⟩,
    by simp [peak],by simp,by simp⟩

namespace Shape
variable (g₀ : Shape C p L b₀ levels) (h : Stride C p L H) (hne : H.Nonempty)
include g₀

omit [DecidableEq V] in
theorem top_le (ht : t ∈ levels) : t ≤ peak p L := by
  rw [← g₀.full]
  exact le_peak id ht

include h hne

omit [DecidableEq V] in
theorem top_lt (ht : t ∈ levels) : t < peak p H :=
  (g₀.top_le ht).trans_lt (h.strict_price hne)

omit [DecidableEq V] in
theorem before_old (ht : t ∈ levels) :
    before (insert (peak p H) levels) t = before levels t := by
  simp only [before,levelsBelow,filter_insert,ite_eq_right (g₀.top_lt h hne ht).asymm]

omit [DecidableEq V] in
theorem before_new :
    before (insert (peak p H) levels) (peak p H) = peak p L := by
  simp only [before,levelsBelow,filter_insert,lt_self_iff_false,ite_false,
    filter_true_of_mem (fun _ he => g₀.top_lt h hne he),g₀.full]

theorem binned (ht : t ∈ levels) :
    binAt (higherTags b₀ p H) (L ∪ H) t= binAt b₀ L t := by
  ext i
  rw [bin_iff,mem_union,bin_iff,higherTags]
  by_cases hi : i ∈ H
  · simp [hi,(g₀.top_lt h hne ht).ne',disjoint_right.mp h.dist.1 hi]
  simp [hi]

theorem added :
    binAt (higherTags b₀ p H) (L ∪ H) (peak p H) = H := by
  ext i
  rw [bin_iff,mem_union,higherTags]
  by_cases hi : i ∈ H
  · simp [hi]
  rw [ite_eq_right hi]
  constructor
  · rintro ⟨hl,he⟩
    exact ((g₀.top_lt h hne (g₀.scale.place _ (hl.resolve_right hi))).ne he).elim
  exact fun hh => (hi hh).elim

omit hne [DecidableEq V] in
theorem price (ht : t ∈ levels) (hx : x ∈ H) : t ≤ frac C*p x :=
  (g₀.top_le ht).trans (frac_times C (h.dist.price h.pos hx))

omit [DecidableEq V] in
theorem double (ht : t ∈ levels) : 2*t ≤ peak p H := by
  linarith only [g₀.top_le ht,h.gap_price hne,peak_nn p L]

theorem extend : Shape C p (L ∪ H) (higherTags b₀ p H) (insert (peak p H) levels) := by
  have hh := h.cap_pos hne
  let d := peak p H
  have tag (i) (hi : i ∈ L) : higherTags b₀ p H i=b₀ i :=
    ite_eq_right (disjoint_left.mp h.dist.1 hi)
  have tag' (i) (hi : i ∈ H) : higherTags b₀ p H i=d := ite_eq_left hi
  refine ⟨⟨g₀.scale.gap,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hh
    exact g₀.scale.active _ hu
  · intro u hu v hv hlt
    rcases mem_insert.mp hu with rfl|hu
    · rcases mem_insert.mp hv with rfl|hv
      · exact (lt_irrefl _ hlt).elim
      exact ((g₀.top_lt h hne hv).not_ge hlt.le).elim
    rcases mem_insert.mp hv with rfl|hv
    · exact g₀.double h hne hu
    exact g₀.scale.double _ hu _ hv hlt
  · intro i hi
    rcases mem_union.mp hi with h₁|h₁
    · rw [tag i h₁];exact mem_insert_of_mem (g₀.scale.place _ h₁)
    rw [tag' i h₁];exact mem_insert_self _ _
  · exact fun _ hi => (mem_union.mp hi).elim (g₀.scale.positive _) (h.pos _)
  · intro i hi
    rcases mem_union.mp hi with h₁|h₁
    · rw [tag i h₁]; exact g₀.scale.covers _ h₁
    rw [tag' i h₁]; exact le_peak _ h₁
  · intro i hi v hv hlt
    have hm : higherTags b₀ p H i ≤ d := by
      rcases mem_union.mp hi with h₁|h₁
      · rw [tag i h₁];exact (g₀.top_lt h hne (g₀.scale.place _ h₁)).le
      exact (tag' i h₁).le
    have hv' := (mem_insert.mp hv).resolve_left (hlt.trans_le hm).ne
    rcases mem_union.mp hi with h₁|h₁
    · rw [tag i h₁] at hlt
      exact g₀.scale.rate _ h₁ _ hv' hlt
    exact g₀.price h hv' h₁
  · rw [h.peak_eq hne]
    exact le_antisymm (peak_le hh.le (fun _ hu =>
      (mem_insert.mp hu).elim (fun h => h.le) (fun h' => (g₀.top_lt h hne h').le)))
      (le_peak id (mem_insert_self _ _))
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · rw [g₀.before_new h hne];exact h.gap_price hne
    rw [g₀.before_old h hne hu]
    exact g₀.space _ hu
  intro i hi
  rcases mem_union.mp hi with h₁|h₁
  · rw [tag i h₁];exact g₀.upper _ h₁
  rw [tag' i h₁]
  exact h.within _ h₁
end Shape

end
end R65.Supply.Sale.Bucket
