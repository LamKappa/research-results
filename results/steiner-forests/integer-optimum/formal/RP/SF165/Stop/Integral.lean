import RP.SF165.Stop.Setup
import RP.SF165.Stop.Promotion
import RP.SF165.Stop.Last

/-! The number of occupied owner components at each layer is measured
on the very same virtual forest K as the physical comparison. -/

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

def liveAt (p : V → ℚ) (m : Mesh) (n : ℕ) :=
  univ.filter fun x => m.time n < p x

def present (g : Net V E D) (K : Finset E) (m : Mesh) (n : ℕ) :=
  light g K (m.time (n+1))

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem present_sub (g : Net V E D) (K : Finset E) (m : Mesh) (n : ℕ) :
    present g K m n ⊆ K := filter_subset _ _

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem present_next (g : Net V E D) (K : Finset E) (m : Mesh) (hh : n ≤ l) :
    present g K m n ⊆ present g K m l :=
  fun _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,
    (mem_filter.mp hv).2.trans_le (m.rising.monotone (Nat.succ_le_succ hh))⟩

omit [DecidableEq V] in
theorem now : x ∈ liveAt p m n ↔ m.time n < p x := by simp [liveAt]

omit [DecidableEq V] in
theorem live_anti (p : V → ℚ) (m : Mesh) (hh : n ≤ l) :
    liveAt p m l ⊆ liveAt p m n :=
  fun _ hv => now.mpr ((m.rising.monotone hh).trans_lt (now.mp hv))

theorem formula (g : Net V E D) (F : Finset E) (m : Mesh) (n : ℕ)
    (hp : ∀ x, 0 ≤ p x) :
    (g.spread F (liveAt p m n):ℚ) =
      ∑ U ∈ g.parts F, mark (m.time n < peak p U) := by
  have h (U) (hu : U ∈ g.parts F) :
      mark (m.time n < peak p U) =
        if (liveAt p m n ∩ U).Nonempty then (1:ℚ) else 0 := by
    have he : m.time n < peak p U ↔ (liveAt p m n ∩ U).Nonempty := by
      constructor
      · intro ht
        obtain ⟨x,hx,hv⟩ := peak_owner hp (g.nonempty_part hu)
        exact ⟨x,mem_inter.mpr ⟨now.mpr (ht.trans_eq hv.symm),hx⟩⟩
      rintro ⟨x,hx⟩
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
      exact (now.mp h₁).trans_le (le_peak _ h₂)
    split
    next h => exact mark_yes (he.mpr h)
    next h => exact mark_no (mt he.mp h)
  rw [sum_congr rfl h,← sum_filter,sum_const,nsmul_eq_mul,mul_one,g.spread_load]

theorem fixed (g : Net V E D) (F : Finset E) (hp : ∀ x, 0 ≤ p x)
    (hg : ∀ x, m.fits (p x)) :
    m.area (fun n => (g.spread F (liveAt p m n):ℚ)) = g.rent F p := by
  have he (n) := formula g F m n hp
  simp only [he]
  rw [Mesh.area_sum]
  apply sum_congr rfl
  intro U hu
  obtain ⟨v,_,hv'⟩ := peak_owner hp (g.nonempty_part hu)
  rw [← hv']
  exact Mesh.duration_exact (hg v) (hp v)

theorem rank_links (hf : g.forest (F ∪ K)) (hd : Disjoint F K)
    (hs : ∀ i ∈ K, (g.ends i).1 ∈ S ∧ (g.ends i).2 ∈ S) :
    g.spread (F ∪ K) S + K.card = g.spread F S := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert i K hi ih =>
    have hh : F ∪ K ⊆ F ∪ insert i K := union_subset_union (Subset.refl _) (subset_insert _ _)
    have hs' := ih (g.forest_sub hf hh) (hd.mono_right (subset_insert _ _))
      (fun _ hj => hs _ (mem_insert_of_mem hj))
    have hc := mem_union_right F (mem_insert_self i K)
    have hn : i ∉ F ∪ K := fun h =>
      (mem_union.mp h).elim (disjoint_right.mp hd (mem_insert_self _ _)) hi
    have he : ¬g.walk (F ∪ K) (g.ends i).1 (g.ends i).2 :=
      fun hw => hf _ hc (g.lift_walk hw (fun _ hj =>
        mem_erase.mpr ⟨fun eq => hn (eq ▸ hj),hh hj⟩))
    obtain ⟨hx,hy⟩ := hs _ (mem_insert_self _ _)
    have hl := g.spread_strict hh hx hy he (g.walk_edge hc)
    have hu := g.spread_union F (insert i K) S
    rw [card_insert_of_notMem hi] at hu ⊢
    omega

theorem remaining (h : Field g N F K p rank a t o w m) (n : ℕ) :
    (g.spread (F ∪ present g K m n) (liveAt p m n):ℚ) =
      g.spread (F ∪ K) (liveAt p m n) +
        ∑ i ∈ K, mark (m.time n < w i) := by
  let L := present g K m n
  have hl : L ⊆ K := present_sub ..
  have hu : F ∪ L ∪ (K \ L) = F ∪ K := by rw [union_assoc,union_sdiff_of_subset hl]
  have hd : Disjoint (F ∪ L) (K \ L) :=
    disjoint_union_left.mpr ⟨h.separate.mono_right sdiff_subset,disjoint_sdiff_self_right⟩
  have hy (i) (hi : i ∈ K) : m.time n < w i ↔ i ∉ L := by
    rw [Mesh.crossing (h.tolls _ hi).1,h.temporary _ hi]
    simp [L,present,light,hi]
  have hs (i) (hi : i ∈ K \ L) :
      (g.ends i).1 ∈ liveAt p m n ∧ (g.ends i).2 ∈ liveAt p m n := by
    obtain ⟨hk,h₁⟩ := mem_sdiff.mp hi
    have hh := (hy _ hk).mpr h₁
    rw [h.temporary _ hk] at hh
    exact ⟨now.mpr (hh.trans_le (h.sides _ hk).1),now.mpr (hh.trans_le (h.sides _ hk).2)⟩
  have hz := rank_links (by rw [hu];exact h.forest) hd hs
  rw [hu] at hz
  have he (i) (hi : i ∈ K) : mark (m.time n < w i) = if i ∉ L then (1:ℚ) else 0 := by
    by_cases he : i ∈ L <;> simp [mark,hy _ hi,he]
  rw [sum_congr rfl he,← sum_filter,show K.filter (fun i => i ∉ L) = K \ L by ext; simp,
    sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hz.symm

theorem historical (h : Field g N F K p rank a t o w m) :
    m.area (fun n => (g.spread (F ∪ present g K m n) (liveAt p m n):ℚ)) = o.G := by
  simp only [remaining h]
  rw [Mesh.area_add,Mesh.area_sum,fixed _ _ h.nn h.heights,← h.quota,add_comm]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro i hi
  exact (Mesh.duration_exact (h.tolls _ hi) (h.lower_price (mem_union_right _ hi)).1).trans
    (h.temporary _ hi)

end Layer

end
end R65.Stop
