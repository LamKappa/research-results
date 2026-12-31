import RP.SF165.Stop.Assignment

/-! Retained mass of distinct points, and completion of the deficits
with singletons in precisely the required missing cells. -/

namespace R65.Stop.Units
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [DecidableEq V] {s b : Finset V} {l : List W} {w : W}
    {a : W → Finset V} {p : V → ℚ} {v : V} {d : V → ℕ} {c : ℚ}

variable {r : Row W} {j : Cell}

theorem place_mass (a : W → Finset V) (p : V → ℚ) (r : Row W) (j : Cell) (w : W) :
    ∑ i, mass p (covered a (place r j w i)) =
      (∑ i, mass p (covered a (r i))) + (mass p (a w) - overlap a p r w j) := by
  rw [place_sum _ _ _ (fun l => mass p (covered a l))]
  rw [covered_add,overlap]
  unfold mass
  have he : (∑ v ∈ a w ∪ covered a (r j), p v) +
      ∑ v ∈ a w ∩ covered a (r j), p v =
      (∑ v ∈ a w, p v) + ∑ v ∈ covered a (r j), p v := sum_union_inter
  linarith only [he]

theorem retained (hp : ∀ v ∈ s, 0 ≤ p v) (hs : ∀ w ∈ l, a w ⊆ s)
    (hc : ∀ v ∈ s, count a l v ≤ visits) :
    (1-Cfg.h)*total (fun w => mass p (a w)) l ≤
      ∑ j, mass p (covered a (assign a p l j)) := by
  induction l with
  | nil => simp [assign,total,mass]
  | cons w l ih =>
    have hsub := hs w List.mem_cons_self
    have h (v : V) (hv : v ∈ s) : count a l v ≤ visits := by
      have hh := hc v hv
      rw [cons] at hh
      exact (Nat.le_add_right ..).trans hh
    have hl := ih (fun _ hw => hs _ (List.mem_cons_of_mem _ hw)) h
    have hu := slot_low (a:=a) (r:=assign a p l) (w:=w) (p:=p)
      (fun _ hv => hp _ (hsub hv)) (fun v hv => (at_most a p l v).trans (h _ (hsub hv)))
    change _ ≤ ∑ j, mass p (covered a
      (place (assign a p l) (slot a p (assign a p l) w) w j))
    rw [place_mass,charge_cons]
    linarith only [hl,hu]

def extra (a : W → Finset V) (r : Row W) (v : V) :=
  let T := occupied a r v
  ((univ \ T).serial.take (visits-T.card)).toFinset

theorem extra_disjoint (a : W → Finset V) (r : Row W) (v : V) :
    Disjoint (occupied a r v) (extra a r v) := by
  apply disjoint_left.mpr
  intro j hj he
  have h : j ∈ (univ \ occupied a r v).serial :=
    List.mem_of_mem_take (List.mem_toFinset.mp he)
  exact (mem_sdiff.mp (mem_serial.mp h)).2 hj

theorem extra_count (a : W → Finset V) (r : Row W) (v : V) :
    (extra a r v).card = visits - (occupied a r v).card := by
  unfold extra
  dsimp only
  rw [List.toFinset_card_of_nodup ((nodup_serial _).take),List.length_take,
    length_serial,card_sdiff_of_subset (subset_univ _),counted]
  exact min_eq_left (Nat.sub_le_sub_right small _)

def supplement (s : Finset V) (a : W → Finset V) (r : Row W) (j : Cell) :=
  s.filter fun i => j ∈ extra a r i

def expanded (s : Finset V) (a : W → Finset V) (r : Row W) (j : Cell) :=
  covered a (r j) ∪ supplement s a r j

theorem completed (hv : v ∈ s) (h : (occupied a r v).card ≤ visits) :
    (univ.filter fun j => v ∈ expanded s a r j).card = visits := by
  have he : (univ.filter fun j => v ∈ expanded s a r j) =
      occupied a r v ∪ extra a r v := by
    ext j
    simp [expanded,supplement,occupied,hv]
  rw [he,card_union_of_disjoint (extra_disjoint ..),extra_count]
  omega

theorem restored (p : V → ℚ) (hs : ∀ j, covered a (r j) ⊆ s)
    (hn : ∀ v ∈ s, (occupied a r v).card ≤ visits) :
    (∑ j, mass p (covered a (r j))) + (∑ j, mass p (supplement s a r j)) =
      visits * mass p s := by
  have hu (j) : mass p (covered a (r j)) + mass p (supplement s a r j) =
      ∑ v ∈ s, if v ∈ expanded s a r j then p v else 0 := by
    have hd : Disjoint (covered a (r j)) (supplement s a r j) := by
      apply disjoint_left.mpr
      intro v hv hv'
      exact disjoint_left.mp (extra_disjoint a r v)
        (mem_filter.mpr ⟨mem_univ j,hv⟩) (mem_filter.mp hv').2
    have he : expanded s a r j ⊆ s := union_subset (hs j) (filter_subset _ _)
    rw [sum_ite_mem,inter_eq_right.mpr he,expanded,sum_union hd]
    rfl
  rw [← sum_add_distrib,sum_congr rfl (fun j _ => hu j),sum_comm,mass,mul_sum]
  exact sum_congr rfl fun v hv => by
    rw [← sum_filter,sum_const,nsmul_eq_mul,completed hv (hn v hv)]

end
end R65.Stop.Units
