import RP.SF165.Supply.Tariff

/-! Occupied endpoint times on the original ordinary clock. A selected
name can be separated at most once per step away from either specified
endpoint, regardless of repeated demand names sharing both endpoints. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

open R67.Era (Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub profile profile_total classify)
open R67.Era.Season (Scene timely)
variable [q₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {L : Finset E} {α : Mask D → Bool} {z₀ : Finset V → ℚ} {o : Occ V E}

open R67.Era (showing)
section
omit [QCode V] [QCode E] [QCode D] [DecidableEq D]

def away (x : V) (o : Occ V E) : ℚ := if x ∉ o.2 then 1 else 0
def singles (g : Net V E D) (F : Finset E) (o : Occ V E) : ℚ :=
  if weight g F o=1 then 1 else 0
def doubles (g : Net V E D) (F : Finset E) (o : Occ V E) : ℚ :=
  if weight g F o=2 then 1 else 0
def passes (g : Net V E D) (F L : Finset E) (o : Occ V E) : ℚ :=
  if weight g F o=2 ∧ 0 < weight g L o then 1 else 0
def indirect (g : Net V E D) (F L : Finset E) (o : Occ V E) : ℚ :=
  if weight g F o=2 ∧ weight g L o=0 then 1 else 0

def doubleTime (g : Net V E D) (F : Finset E) (T : Finset (Era V E)) (i : Mask D) :=
  ∑ r ∈ T, if (showing g r i).card=2 ∧
    (∀ U ∈ showing g r i, g.width F (tag U)=2) then r.len else 0

omit q₀ in
theorem occurrences (f : Occ V E → ℚ) :
    total (timesOf g T i) f =
      ∑ r ∈ T,(∑ U ∈ showing g r i,f ⟨r,U⟩)*r.len := by
  rw [←total.within,total.over]
  simp only [sumOver,showing,letter,sum_filter,sum_mul]

omit q₀ [Fintype D] [Fintype V] [DecidableEq E] in
theorem one_side (hd : word g U d≠0) (hx : x ∉ U) (hs : Transport.side g d x) :
    (g.ask d).1 ∈ U ∨ (g.ask d).2 ∈ U := by
  rcases hs with rfl|rfl
  · exact .inr (by by_contra h;exact hd (by simp [word,R67.Net.sig,tag,hx,h]))
  exact .inl (by by_contra h;exact hd (by simp [word,R67.Net.sig,tag,hx,h]))

omit q₀ in
theorem opposite_count (r : Era V E) (hd : i d ≠ 0) (hs : Transport.side g d x) :
    ((showing g r i).filter fun U => x ∉ U).card ≤ 1 := by
  apply card_le_one.mpr
  intro U hu W hw
  obtain ⟨hu,hx⟩ := mem_filter.mp hu
  obtain ⟨hw,hx'⟩ := mem_filter.mp hw
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  obtain ⟨hw,he'⟩ := mem_filter.mp hw
  have h₀ := one_side (he.symm ▸ hd : word g U d≠0) hx hs
  have h₁ := one_side (he'.symm ▸ hd : word g W d≠0) hx' hs
  have hh (v : V) (h : v ∈ U) (h' : v ∈ W) : U=W :=
    ((g.eq_of_in_part (Era.parent_part hu) v).mp h).trans
      ((g.eq_of_in_part (Era.parent_part hw) v).mp h').symm
  rcases hs with rfl|rfl
  · exact hh _ (h₀.resolve_left hx) (h₁.resolve_left hx')
  exact hh _ (h₀.resolve_right hx) (h₁.resolve_right hx')

theorem away_bound (c : Scene g P F h Y T)
    (hi : i ∈ g.labels P h) (hd : i d ≠ 0) (hs : Transport.side g d x) :
    total (timesOf g T i) (away x) ≤ g.lastVisit P h i := by
  rw [occurrences]
  apply le_trans _ (Era.time_prefix c.clock (R67.Net.endpoint_pos c.history hi).le)
  rw [sum_filter]
  apply sum_le_sum
  intro r hr
  simp only [away,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  split
  · exact mul_le_of_le_one_left r.pos.le (Nat.cast_le_one.mpr (opposite_count r hd hs))
  next hn =>
    have he : showing g r i=∅ := by
      apply eq_empty_of_forall_notMem
      intro U hu
      obtain ⟨hu,hz⟩ := mem_filter.mp hu
      exact hn (hz ▸ Era.late_bound c.clock c.history hr hu)
    simp [he]

theorem double_sum (c : Scene g P F h Y T) (R : Finset D) (i : Mask D) :
    total (timesOf g T i) (doubles g F)=(span c R i).via+(span c R i).other := by
  let f := R67.Price.Stats.vector 0 1 1 0
  have hx := span_dot c R i f
  simp only [Dues.dot,f,R67.Price.Stats.vector,zero_mul,one_mul,zero_add,add_zero] at hx
  apply Eq.trans _ hx
  apply total.eq
  intro o _
  unfold column classify doubles Era.weight
  split_ifs <;> first | rfl | omega

theorem passes_sum (c : Scene g P F h Y T) (R : Finset D) (i : Mask D) :
    total (timesOf g T i) (passes g F (support F c.paths R))=(span c R i).via := by
  have hx := span_dot c R i (R67.Price.Stats.vector 0 1 0 0)
  simp only [Dues.dot,R67.Price.Stats.vector,zero_mul,one_mul,zero_add,add_zero] at hx
  apply Eq.trans _ hx
  apply total.eq
  intro o _
  unfold column classify passes Era.weight
  split_ifs <;> first | rfl | omega

omit q₀ in
theorem paired_bound (g : Net V E D) (F : Finset E) (T : Finset (Era V E)) (i : Mask D) :
    2*doubleTime g F T i ≤ total (timesOf g T i) (doubles g F) := by
  rw [occurrences,doubleTime,mul_sum]
  apply sum_le_sum
  intro r _
  split
  next h =>
    have h₁ : (∑ U ∈ showing g r i,doubles g F ⟨r,U⟩)=2 := by
      rw [sum_congr rfl (f:=fun U => doubles g F ⟨r,U⟩) (g:=fun _ => 1) (fun U hu => ite_eq_left (h.2 _ hu)),
        sum_const,h.1]
      norm_num
    rw [h₁]
  rw [mul_zero]
  exact mul_nonneg (sum_nonneg fun _ _ => by unfold doubles;split <;> norm_num) r.pos.le

end
end
end R65.Supply.Pins
