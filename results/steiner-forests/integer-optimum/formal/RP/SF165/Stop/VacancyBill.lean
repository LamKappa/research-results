import RP.SF165.Stop.Faint
import RP.SF165.Stop.Allowance
import RP.SF165.Stop.Early

/-! Global cancellation on the same actual forest. B is all local
one-child vacancies and B' is the loss between local and global true
winners. The two terms are charged together, prior to integration. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

variable [QCode V] (h : Field g N F K p rank a t o w m)
include h

def count (g : Net V E D) (F K : Finset E) (p : V → ℚ) (a : Finset V → Crown V)
    (w : E → ℚ) (m : Mesh) (n : ℕ) :=
  ∑ U ∈ g.parts F, ((sheet g F K p a w m U).vacancy (preference g F p a) n).card

theorem seed_bound (n : ℕ) :
    count g F K p a w m n + g.spread (merged g F K p a w m n) (seeds g F K p a w m n) ≤
    g.spread (merged g F K p a w m n) (ports g F K p m n) + (owned g F K p a w m n).card := by
  have hh := sum_le_sum fun _ hu => local_charge h hu n
  rw [sum_add_distrib,sum_add_distrib,sum_spread (merged_sub ..),
    sum_spread (merged_sub ..),← sum_filter,sum_const,smul_eq_mul,mul_one] at hh
  exact hh

theorem count_bound (hs : Shelter g F K p a) (n : ℕ) :
    let P := liveAt p m n
    let R := merged g F K p a w m n
    let L := present g K m n
    count g F K p a w m n + g.spread R P + g.spread (F ∪ L) P ≤
      g.spread (R ∪ L) P + g.spread F P + (owned g F K p a w m n).card +
        (exceptional g F K p a w m n).card := by
  intro P R L
  let B := count g F K p a w m n
  let D := (owned g F K p a w m n).card
  have hh := seed_bound h n
  have hr : B-D + g.spread R (seeds g F K p a w m n) ≤ g.spread R (ports g F K p m n) := by
    have ht : g.spread R (seeds g F K p a w m n) ≤ g.spread R (ports g F K p m n) :=
      card_le_card (image_mono _ (filter_subset _ _))
    change B + g.spread R (seeds g F K p a w m n) ≤ g.spread R (ports g F K p m n) + D at hh
    omega
  have hl : L ⊆ K := present_sub ..
  have ht := charge_rank (g.forest_sub h.forest (union_subset_union (Subset.refl F) hl))
    (h.separate.mono_right hl) (merged_sub ..) (seeded g F K p a w m n) hr
    (same_ports h.nn (Subset.refl F) K m n)
    (same_ports h.nn subset_union_left K m n)
    (extra_ranks h hs n)
  change B-D + g.spread R P + g.spread (F ∪ L) P ≤
    g.spread (R ∪ L) P + g.spread F P + (exceptional g F K p a w m n).card at ht
  change B + _ + _ ≤ _ + _ + D + _
  omega

theorem pointwise (hs : Shelter g F K p a) (n : ℕ) :
    (count g F K p a w m n:ℚ) +
      g.spread (merged g F K p a w m n) (liveAt p m n) +
      g.spread (F ∪ present g K m n) (liveAt p m n) ≤
    (g.spread (pool g F K p a w m n) (liveAt p m n):ℚ) +
      (g.spread F (liveAt p m n):ℚ) + (owned g F K p a w m n).card +
      (exceptional g F K p a w m n).card := by
  unfold pool
  exact_mod_cast count_bound h hs n

omit h in
theorem total_vacancy :
    m.area (fun n => (count g F K p a w m n:ℚ)) =
      ∑ U ∈ g.parts F, (sheet g F K p a w m U).vacancyTime (preference g F p a) := by
  unfold count
  simp only [Nat.cast_sum]
  rw [Mesh.area_sum]
  rfl

theorem total_local :
    m.area (fun n => (g.spread (merged g F K p a w m n) (liveAt p m n):ℚ)) =
    ∑ U ∈ g.parts F, ∑ v ∈ (sheet g F K p a w m U).support,
      (sheet g F K p a w m U).credit (preference g F p a) v := by
  let f := preference g F p a
  have he (n) :
      (g.spread (merged g F K p a w m n) (liveAt p m n):ℚ) =
      ∑ U ∈ g.parts F, (((sheet g F K p a w m U).occupied f n).card:ℚ) := by
    rw [← sum_spread (merged_sub ..),Nat.cast_sum]
    exact sum_congr rfl fun _ hu => congrArg Nat.cast (local_count h hu f n).symm
  simp only [he]
  rw [Mesh.area_sum]
  apply sum_congr rfl
  intro U _
  exact (Cut.Scan.credit_total (a:=sheet g F K p a w m U) (f:=f)
    (Cut.Preference.by_prize_valid _ _ _)).symm

end Layer

end
end R65.Stop
