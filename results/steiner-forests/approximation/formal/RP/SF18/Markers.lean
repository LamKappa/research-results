import RP.SF18.EraTwin
namespace RSF
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}


abbrev Mark (V E D : Type) := Era V E × D

def lastOf (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (m : Mark V E D) :=
  m.1 ∈ T ∧ Solo g P F m.1 m.2 ∧
    ∀ z ∈ T, ∀ e, Solo g P F z e → g.target P F m.2 = g.target P F e → z.finish ≤ m.1.finish

structure Marks (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (A : Finset (Mark V E D)) : Prop where
  valid : ∀ m ∈ A, lastOf g P F T m
  unique : ∀ m ∈ A, ∀ n ∈ A, g.target P F m.2 = g.target P F n.2 → m=n
  covers : ∀ r ∈ T, ∀ d, Solo g P F r d → ∃ m ∈ A, g.target P F m.2 = g.target P F d

theorem marks_exist [Fintype D] (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) :
    ∃ A, Marks g P F T A := by
  let K := (T ×ˢ (univ : Finset D)).filter (lastOf g P F T)
  let f : Mark V E D → Finset V := fun m => g.target P F m.2
  have hf : Set.SurjOn f K ↑(K.image f) := by
    intro z hz
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    exact ⟨x,hx,he⟩
  obtain ⟨A,ha,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hf
  refine ⟨A,fun m hm => (mem_filter.mp (show m ∈ K from ha hm)).2,
    fun _ hm _ hn => hi hm hn,?_⟩
  intro r hr d hd
  let S := (T ×ˢ (univ : Finset D)).filter fun m =>
    Solo g P F m.1 m.2 ∧ f m = g.target P F d
  have hn : (r,d) ∈ S :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hr,mem_univ _⟩,hd,rfl⟩
  obtain ⟨m,hm,hmax⟩ := exists_max_image S (fun m => m.1.finish) ⟨_,hn⟩
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hm
  have hk : m ∈ K := by
    refine mem_filter.mpr ⟨h1,(mem_product.mp h1).1,h2,?_⟩
    intro z hz e hs ho
    apply hmax (z,e)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hz,mem_univ _⟩,hs,ho.symm.trans h3⟩
  have hh : f m ∈ A.image f := by rw [he]; exact mem_image_of_mem _ hk
  obtain ⟨n,hn,he'⟩ := mem_image.mp hh
  exact ⟨n,hn,he'.trans h3⟩

def starts (g : Net V E D) (r : Era V E) (C : Finset V) (m : Mark V E D) :=
  r.finish ≤ m.1.finish ∧ place g r m.2 = C

def alone (g : Net V E D) (P F : Finset E) (r : Era V E) (C : Finset V) :=
  (localRows g r C).card=2 ∧ ¬g.multiOwner P F (pendingSet g r C)

variable {A : Finset (Mark V E D)} {m n : Mark V E D}
    (hc : ActualClock g P F h Y T) (ha : Marks g P F T A)
include ha hc

theorem one_start (hr : r ∈ T) (hm : m ∈ A) (hn : n ∈ A)
    (hs : starts g r C m) (ht : starts g r C n) : m = n := by
  have one (q z : Mark V E D) (hq : q ∈ A) (hz : z ∈ A)
      (hs : starts g r C q) (ht : starts g r C z) (h : q.1.finish ≤ z.1.finish) :
      q=z := by
    obtain ⟨h1,h2,_⟩ := ha.valid _ hq
    obtain ⟨h3,h4,_⟩ := ha.valid _ hz
    have hw := prior_wait (hc.nested h1 h3 h).1 h4.1
    have hp := nest_places (hc.nested hr h1 hs.1).2 (ht.2.trans hs.2.symm)
    exact ha.unique q hq z hz (h2.owner (pendingSet_iff.mpr ⟨hw,hp⟩))
  rcases le_total m.1.finish n.1.finish with h|h
  · exact one _ _ hm hn hs ht h
  · exact (one _ _ hn hm ht hs h).symm

theorem must_start (hr : r ∈ T) (hs : C ∈ clusters g r)
    (hal : alone g P F r C) : ∃ m ∈ A, starts g r C m := by
  obtain ⟨d,hd,rfl⟩ := attached (hc.sound _ hr) hs
  have h0 : Solo g P F r d := ⟨hd,hal⟩
  obtain ⟨m,hm,he⟩ := ha.covers _ hr d h0
  exact ⟨m,hm,(ha.valid _ hm).2.2 r hr d h0 he,owner_place hc hr he⟩

omit hc in
theorem private_label (hm : m ∈ A) (hn : n ∈ A)
    (he : label g m.1 m.2 = label g n.1 n.2) : m=n := by
  have h1 := (ha.valid _ hm).2.1
  have h2 := (ha.valid _ hn).2.1
  have e : label g m.1 m.2 n.2 ≠ 0 := by rw [he]; exact h2.user
  exact ha.unique _ hm _ hn (h1.owner e)

end Era
end
end RSF

