import EF.Invariants
import Mathlib.Data.Finset.Max

/-! The list T contains a dispatch time for each offline bin, with multiplicities.
At each time t, h(t) is the minimum final load present, capped at one half.
The item price uses the cheapest *possible* offline time, so equal copies of
a triple can be treated identically even in different offline bins. -/

noncomputable section
namespace OBP.EF
open Multiset

def Pos (s : Bin) : Prop := ∀ x ∈ s, 0 < x.s

theorem Pos.sub {s u : Bin} (h : Pos s) (hu : u ≤ s) : Pos u :=
  fun x hx => h x (mem_of_le hu hx)

theorem pos_of_valid {xs : List Item} (hv : Valid xs) : Pos (xs : Bin) := by
  induction xs with
  | nil => simp [Pos]
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp (mem_coe.mp hy) with rfl|hy
    · exact hv.2.2.2.1
    exact ih hv.1 y (mem_coe.mpr hy)

theorem Pos.zero {s : Bin} (h : Pos s) : 0 ≤ vol s := by
  apply sum_nonneg
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
  exact (h x hx).le

theorem within {b : Bin} {bs : List Bin} (hb : b ∈ bs) : b ≤ bs.sum :=
  List.single_le_sum (fun _ _ => Multiset.zero_le _) b hb

def Avail (T : List ℝ) (s : Bin) : Prop :=
  ∀ x ∈ s, ∃ t ∈ T, x.a ≤ t ∧ t ≤ x.d

theorem Avail.sub {T : List ℝ} {s u : Bin} (h : Avail T s) (hu : u ≤ s) : Avail T u :=
  fun x hx => h x (mem_of_le hu hx)

def Rate (bs : List Bin) (h : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ h t ∧ h t ≤ 1/2 ∧
    (∀ b ∈ bs, Here b t → h t ≤ vol b) ∧
    (h t = 1/2 ∨ ∃ b ∈ bs, Here b t ∧ h t = vol b)

theorem rate_exists {bs : List Bin} (hp : Pos bs.sum) : ∃ h, Rate bs h := by
  classical
  have hh (t : ℝ) : ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1/2 ∧
      (∀ b ∈ bs, Here b t → y ≤ vol b) ∧
      (y = 1/2 ∨ ∃ b ∈ bs, Here b t ∧ y = vol b) := by
    by_cases h : ∀ b ∈ bs, Here b t → 1/2 ≤ vol b
    · exact ⟨1/2,by norm_num,le_rfl,h,Or.inl rfl⟩
    push Not at h
    obtain ⟨b,hb,here,small⟩ := h
    let F := bs.toFinset.filter (fun c => Here c t)
    have mem (c : Bin) : c ∈ F ↔ c ∈ bs ∧ Here c t := by simp [F]
    have mb := (mem b).mpr ⟨hb,here⟩
    obtain ⟨c,hc,mc⟩ := F.exists_min_image vol ⟨b,mb⟩
    obtain ⟨hc',ct⟩ := (mem c).mp hc
    exact ⟨vol c,(hp.sub (within hc')).zero,(mc b mb).trans small.le,
      fun d hd ht => mc d ((mem d).mpr ⟨hd,ht⟩),.inr ⟨c,hc',ct,rfl⟩⟩
  exact Classical.axiomOfChoice hh

def Cheap (T : List ℝ) (h : ℝ → ℝ) (u : Item → ℝ) : Prop :=
  ∀ x : Item, (∃ t ∈ T, x.a ≤ t ∧ t ≤ x.d) →
    (∃ t ∈ T, x.a ≤ t ∧ t ≤ x.d ∧ u x = h t) ∧
    ∀ t ∈ T, x.a ≤ t → t ≤ x.d → u x ≤ h t

theorem cheap_exists (T : List ℝ) (h : ℝ → ℝ) : ∃ u, Cheap T h u := by
  classical
  have hu (x : Item) : ∃ a, (∃ t ∈ T, x.a ≤ t ∧ t ≤ x.d) →
      (∃ t ∈ T, x.a ≤ t ∧ t ≤ x.d ∧ a = h t) ∧
      ∀ t ∈ T, x.a ≤ t → t ≤ x.d → a ≤ h t := by
    by_cases hx : ∃ t ∈ T, x.a ≤ t ∧ t ≤ x.d
    · let F := T.toFinset.filter (fun t => x.a ≤ t ∧ t ≤ x.d)
      have mem (t : ℝ) : t ∈ F ↔ t ∈ T ∧ x.a ≤ t ∧ t ≤ x.d := by simp [F]
      obtain ⟨t,ht,hw⟩ := hx
      obtain ⟨s,hs,mi⟩ := F.exists_min_image h ⟨t,(mem t).mpr ⟨ht,hw⟩⟩
      obtain ⟨h1,h2,h3⟩ := (mem s).mp hs
      exact ⟨h s,fun _ => ⟨⟨s,h1,h2,h3,rfl⟩,fun v hv ha hd => mi v ((mem v).mpr ⟨hv,ha,hd⟩)⟩⟩
    exact ⟨0,fun p => (hx p).elim⟩
  exact Classical.axiomOfChoice hu

def paid (u : Item → ℝ) (b : Bin) := (b.map (fun x => 4 * u x * x.s)).sum
@[simp] theorem paid_zero (u) : paid u 0 = 0 := by simp [paid]
@[simp] theorem paid_add (u) (b c) : paid u (b+c) = paid u b + paid u c := by simp [paid]
@[simp] theorem paid_cons (u) (x) (b) :
    paid u (x ::ₘ b) = 4 * u x * x.s + paid u b := by simp [paid]

inductive Plan : List ℝ → Bin → Prop
  | nil : Plan [] 0
  | add {T s t b} : Covers b t → vol b ≤ 1 → Plan T s → Plan (t :: T) (b+s)

theorem plan_of_pack {n : ℕ} {s : Bin} (h : Pack n s) : ∃ T, Plan T s ∧ T.length = n := by
  induction h with
  | nil => exact ⟨_,.nil,rfl⟩
  | add hf _ ih =>
    obtain ⟨T,hT,hk⟩ := ih
    obtain ⟨hv,t,ht⟩ := hf
    exact ⟨_,.add ht hv hT,by simp [hk]⟩

theorem Plan.avail {T : List ℝ} {s : Bin} (h : Plan T s) : Avail T s := by
  induction h with
  | nil => simp [Avail]
  | @add T s t b hc _ _ ih =>
    intro x hx
    rcases mem_add.mp hx with hx|hx
    · exact ⟨t,by simp,hc x hx⟩
    obtain ⟨r,hr,hw⟩ := ih x hx
    exact ⟨r,by simp [hr],hw⟩

theorem paid_upper {b : Bin} {u : Item → ℝ} {p : ℝ} (hp : Pos b)
    (h : ∀ x ∈ b, u x ≤ p) : paid u b ≤ 4*p * vol b := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons x b ih =>
    rw [paid_cons,vol_cons,mul_add]
    obtain ⟨hx,ht⟩ := forall_mem_cons.mp h
    obtain ⟨px,pt⟩ := forall_mem_cons.mp hp
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) px.le) (ih pt ht)

theorem Plan.cost {bs : List Bin} {h : ℝ → ℝ} {u : Item → ℝ} {T U : List ℝ}
    {s : Bin} (pl : Plan T s) (hp : Pos s) (hr : Rate bs h) (hu : Cheap U h u)
    (ht : ∀ t ∈ T, t ∈ U) :
    paid u s + (T.map (fun t => 3-4*h t)).sum ≤ 3 * (T.length : ℝ) := by
  induction pl with
  | nil => simp
  | @add T s t b hc hv _ ih =>
    obtain ⟨ht',ht⟩ := List.forall_mem_cons.mp ht
    have rest := ih (hp.sub (le_add_left _ _)) ht
    have hl : ∀ x ∈ b, u x ≤ h t := by
      intro x hx
      have hw := hc x hx
      exact (hu x ⟨t,ht',hw⟩).2 t ht' hw.1 hw.2
    have he := paid_upper (hp.sub (le_add_right _ _)) hl
    have hz := (hr t).1
    rw [paid_add, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left hv hz]

end OBP.EF
