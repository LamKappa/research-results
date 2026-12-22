import RP.Exchange.SplitTree
namespace Exchange.Resolved
open Finset Chain
open scoped Classical
noncomputable section
variable {d b n : ℕ} (g : Diagram d b n) (m : ℕ)

def added (S : Finset (Arc g)) := edgeList (material g S)
def backup := allChains g (tagSet (univ : Finset (Old d b n)) univ)

theorem backup_ok : usable g (backup g) := by
  apply lift_feasible
  rw [tagSet,on_listed]
  exact g.all_stars

theorem old_only {S : Finset (Arc g)} (h : added g S = ∅) : S ⊆ augmentedTree g := by
  rintro ((e|x)|a) he
  · simp [augmentedTree,Retained,tagSet]
  · have hm : x ∈ added g S := by simpa [added] using he
    simp [h] at hm
  · exact all_inr ..

theorem basic_forced {S : Finset (Arc g)} (hd : 2 ≤ d) (hf : usable g S)
    (h : added g S = ∅) : basic g ⊆ S := by
  have ho := original g hf
  obtain ⟨R,he⟩ := physical_read (S:=material g S)
  change onSet (material g S) = kept R (added g S) at he
  rw [h] at he
  rw [he] at ho
  rw [g.minimal R hd ho] at he
  rintro (e|a) ha
  · have hx := mem_listed.mp ((basic_inl ..).mp ha)
    rw [← he] at hx
    exact (mat ..).mp (is_on.mp hx)
  · by_contra he'
    have hs : S ⊆ (augmentedTree g).erase (Sum.inr a) :=
      fun j hj => mem_erase.mpr ⟨fun heq => he' (heq ▸ hj),old_only _ h hj⟩
    obtain ⟨f,hf',hne⟩ := separate _ (basic_subset _ ha)
    have hends : f (first (owner g) a.1) = f (last (owner g) a.1) := by
      obtain ⟨v,hv⟩ := (basic_inr ..).mp ha
      rw [hv]
      exact along _ hf' (larger _ hs (hf (.inl ⟨v,rfl,rfl⟩)))
    apply hne
    exact one_break (owner g) f a hends (fun j _ hj =>
      hf' (.inr j) (mem_erase.mpr ⟨fun h => hj (Sum.inr.inj h),all_inr ..⟩))

theorem basic_high (hm : 4 ≤ m) :
    spent g m (basic g) ≤ multiplier g * before m d b n + small g := by
  have h := cost_cap g m (basic g)
  rwa [base_mat,show amount (price m) (Retained (∅ : Finset (Old d b n))) = _ from
    physical_set m ∅ (∅ : Finset (Leaf d b n)),price_T m hm] at h

theorem basic_low (hm : 4 ≤ m) :
    multiplier g * before m d b n ≤ spent g m (basic g) := by
  rw [cost_split,base_mat]
  change _ ≤ multiplier g * amount (price m) (tagSet (∅ : Finset (Old d b n)) ∅) + _
  rw [physical_set,price_T _ hm]
  exact Nat.le_add_right ..

theorem backup_cap :
    spent g m (backup g) ≤ multiplier g * (d*b*(n+2)*(m+1)) + small g := by
  have h := cost_cap g m (backup g)
  rwa [backup,all_mat,physical_set,price_F] at h

theorem old_inclusion {S : Finset (Arc g)} (h : S ⊆ basic g) : added g S = ∅ := by
  ext x
  simp only [added,new_part,mat,notMem_empty,iff_false]
  intro hx
  have := h hx
  simp [Retained,tagSet] at this

theorem positive_new {x : Leaf d b n} {S : Finset (Arc g)} (h : x ∈ added g S) :
    multiplier g * (m+1) ≤ spent g m S := by
  have hx : Sum.inl (Sum.inr x) ∈ S := by simpa [added] using h
  exact amount_one (weight g m) hx

theorem added_bound (P S : Finset (Arc g)) (hp : P ⊆ basic g) (h : P ⊆ S) :
    spent g m P + (added g S).card * (multiplier g*(m+1)) ≤ spent g m S := by
  let f := fun x : Leaf d b n => (Sum.inl (Sum.inr x) : Arc g)
  have hl : (added g S).image f ⊆ S \ P := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have hx' : f x ∈ S := by simpa [f,added] using hx
    have hn : f x ∉ P := by
      intro h'
      have := hp h'
      simp [f,Retained,tagSet] at this
    exact mem_sdiff.mpr ⟨hx',hn⟩
  have hi : Function.Injective f := fun _ _ e => Sum.inr.inj (Sum.inl.inj e)
  have hc := amount_le (weight g m) hl
  rw [amount,sum_image hi.injOn] at hc
  simp only [f,weight,Sum.elim_inl,price,Sum.elim_inr,sum_const,nsmul_eq_mul,Nat.cast_id] at hc
  apply (Nat.add_le_add_left hc _).trans_eq
  exact (Nat.add_comm ..).trans (sum_sdiff h)

variable {m g} {s : ℕ} {ε : ℝ}
theorem split_stable (w : Family ε m s g) {S : Finset (Arc g)} (hf : usable g S)
    (hs : (g.hubs (added g S)).card ≤ s) :
    spent g m (basic g) ≤ spent g m S := by
  by_cases he : added g S = ∅
  · exact amount_le _ (basic_forced _ w.large hf he)
  have hp := original _ hf
  obtain ⟨R,hr⟩ := physical_read (S:=material g S)
  rw [hr] at hp
  have h := w.pointwise g.base_admissible _ _ hp hs
  rw [price_T m w.weight,fee,← hr,quoted] at h
  have ha : 0 < (edgeList (material g S)).card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hq : before m d b n + 1 ≤ amount (price m) (material g S) := by omega
  have hl := Nat.mul_le_mul_left (multiplier g) hq
  apply (basic_high g m w.weight).trans
  rw [mul_add,mul_one] at hl
  rw [cost_split]
  have := show small g ≤ multiplier g by unfold multiplier;omega
  omega

theorem minimal_split (w : Family ε m s g) {S : Finset (Arc g)}
    (h : S ⊆ basic g) (hf : usable g S) : S = basic g :=
  Subset.antisymm h (basic_forced _ w.large hf (old_inclusion _ h))

end
end Exchange.Resolved
