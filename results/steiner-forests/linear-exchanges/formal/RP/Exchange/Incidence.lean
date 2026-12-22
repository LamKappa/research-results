import RP.Exchange.Numerics

/-! Each column of a layer is an independent permutation. The two layers
assigned to a rail identify the two distinguished leaves on each of its arms. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section

abbrev Rail (d : ℕ) := Fin d
abbrev Layer (d : ℕ) := Rail d × Bool
abbrev Arm (d b : ℕ) := Rail d × Fin b
abbrev Hub (d b : ℕ) := Layer d × Fin b
abbrev Slot (d : ℕ) := Rail d × Layer d
abbrev Draw (d b : ℕ) := Slot d → Equiv.Perm (Fin b)

variable {d b : ℕ}

theorem arm_size : Fintype.card (Arm d b) = d*b := by simp [Arm,Rail]
theorem hub_size : Fintype.card (Hub d b) = 2*d*b := by simp [Hub,Layer,Rail,Nat.mul_comm]
theorem layer_size : Fintype.card (Layer d) = 2*d := by simp [Layer,Rail,Nat.mul_comm]

def whereAt (π : Draw d b) (g : Hub d b) (a : Rail d) : Arm d b :=
  (a,π (a,g.1) g.2)
def hubOf (π : Draw d b) (i : Arm d b) (l : Layer d) : Hub d b :=
  (l,(π (i.1,l)).symm i.2)

@[simp] theorem where_hub (π : Draw d b) (i : Arm d b) (l : Layer d) :
    whereAt π (hubOf π i l) i.1 = i := by simp [whereAt,hubOf]
@[simp] theorem hub_where (π : Draw d b) (g : Hub d b) (a : Rail d) :
    hubOf π (whereAt π g a) g.1 = g := by simp [whereAt,hubOf]

def neighbors (π : Draw d b) (J : Finset (Hub d b)) : Finset (Arm d b) :=
  (J ×ˢ univ).image fun ga => whereAt π ga.1 ga.2

theorem mem_neighbors {π : Draw d b} {J : Finset (Hub d b)} {g : Hub d b}
    (hg : g ∈ J) (a : Rail d) : whereAt π g a ∈ neighbors π J :=
  mem_image.mpr ⟨(g,a),mem_product.mpr ⟨hg,mem_univ _⟩,rfl⟩

def slice {I : Type} [DecidableEq I] (J : Finset (I × Fin b)) (i : I) :=
  univ.filter fun x => (i,x) ∈ J

theorem slice_bound {I : Type} [DecidableEq I] (J : Finset (I × Fin b)) (i : I) :
    (slice J i).card ≤ J.card := by
  apply card_le_card_of_injOn (fun j => (i,j))
  · intro j h
    exact (mem_filter.mp h).2
  · exact fun _ _ _ _ h => congrArg Prod.snd h

theorem slice_total {I : Type} [DecidableEq I] [Fintype I] (J : Finset (I × Fin b)) :
    (∑ i, (slice J i).card) = J.card := by
  have h : (∑ i, (slice J i).card) =
      ∑ i : I, (J.filter fun x => x.1 = i).card := by
    apply sum_congr rfl
    intro i _
    apply card_bij (fun x _ => (i,x))
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
    · exact fun _ _ _ _ h => congrArg Prod.snd h
    · rintro ⟨a,x⟩ h
      obtain ⟨hx,ha⟩ := mem_filter.mp h
      change a = i at ha
      subst i
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  exact h.trans (card_eq_sum_card_fiberwise (s:=J) (f:=Prod.fst) (t:=univ)
    (fun _ _ => mem_univ _)).symm

def hits (J : Finset (Hub d b)) (T : Finset (Arm d b)) : Finset (Draw d b) :=
  Fintype.piFinset (fun v : Slot d => into (slice J v.2) (slice T v.1))

theorem hits_of_subset {π : Draw d b} {J : Finset (Hub d b)} {T : Finset (Arm d b)}
    (h : neighbors π J ⊆ T) : π ∈ hits J T := by
  apply Fintype.mem_piFinset.mpr
  intro v
  simp only [into, mem_filter, mem_univ, true_and]
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,h (mem_neighbors (mem_filter.mp hx).2 v.1)⟩

theorem hits_count (J : Finset (Hub d b)) (T : Finset (Arm d b))
    (hs : 2*J.card ≤ b) :
    (hits J T).card * b^(d*J.card) ≤
       Fintype.card (Draw d b) * (2*T.card)^(d*J.card) := by
  have hv : ∀ v : Slot d,
      (into (slice J v.2) (slice T v.1)).card * b^(slice J v.2).card ≤
      Fintype.card (Equiv.Perm (Fin b)) * (2*T.card)^(slice J v.2).card := fun v =>
    into_le _ _ (Fintype.card_fin _) ((Nat.mul_le_mul_left 2 (slice_bound ..)).trans hs)
      (slice_bound ..)
  have hsum : ∑ v : Slot d,(slice J v.2).card = d*J.card := by
    rw [Fintype.sum_prod_type]
    simp [slice_total,Rail]
  have h := Finset.prod_le_prod (s:=univ) (fun i _ => hv i)
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,hsum] at h
  unfold hits Draw
  rw [Fintype.card_piFinset,Fintype.card_pi]
  exact h

end
end Exchange
