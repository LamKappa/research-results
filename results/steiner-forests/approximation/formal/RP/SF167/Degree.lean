import RP.SF167.Blocks
/-! The replay degree inequality for arbitrary (also nonminimal) additional
material. The minimality used here is relative only to the merged prefix. -/
namespace R67.Net
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V] (g : Net V E D)
variable {P B H : Finset E} {S : Finset V}

def awake (P B : Finset E) := (g.parts B).filter fun S =>
    ∃ v ∈ S, g.block P v ∈ g.active P

theorem awake_self (P : Finset E) : g.awake P P = g.active P := by
  ext S
  rw [awake,mem_filter]
  constructor
  · rintro ⟨hs,v,hv,ha⟩
    rwa [(g.eq_of_in_part hs v).mp hv]
  · intro ha
    have h1 := (mem_filter.mp ha).1
    obtain ⟨v,_,rfl⟩ := mem_image.mp h1
    exact ⟨h1,v,g.block_self _ _,ha⟩

theorem awake_hit {x : V} (ha : g.block P x ∈ g.active P) (B : Finset E) :
    g.block B x ∈ g.awake P B := mem_filter.mpr ⟨g.mem_parts _ _,x,g.block_self B _,ha⟩

theorem awake_contains (hpb : P ⊆ B) : g.active B ⊆ g.awake P B := by
  intro S hs
  have h1 := g.active_need hs
  obtain ⟨d,hd⟩ : ∃ d, g.sig (tag S) d ≠ 0 := by
    by_contra! hn
    exact h1 (funext hn)
  have hS := (mem_filter.mp hs).1
  have hh : ¬ g.walk P (g.ask d).1 (g.ask d).2 := by
    intro hw
    exact hd (sub_eq_zero.mpr (g.walk_const (g.lift_walk hw hpb) (g.active_closed hs)))
  have hx : g.block P (g.ask d).1 ∈ g.active P := by
    refine mem_filter.mpr ⟨g.mem_parts _ _,fun h => ?_⟩
    have eq := congrFun h d
    have nh := mt g.in_block.mp (mt (fun w => g.walk_symm w) hh)
    simp [sig,tag,nh,g.block_self] at eq
  have hy : g.block P (g.ask d).2 ∈ g.active P := by
    refine mem_filter.mpr ⟨g.mem_parts _ _,fun h => ?_⟩
    have eq := congrFun h d
    simp [sig,tag,show (g.ask d).1 ∉ g.block P (g.ask d).2 from mt g.in_block.mp hh,
      g.block_self] at eq
  by_cases left : (g.ask d).1 ∈ S
  · exact mem_filter.mpr ⟨hS,_,left,hx⟩
  by_cases right : (g.ask d).2 ∈ S
  · exact mem_filter.mpr ⟨hS,_,right,hy⟩
  simp [sig,tag,left,right] at hd

theorem hit_cross (h : g.Minimal P H) (ht : S ∈ g.hit P H) :
    ∃ e ∈ H, g.jump (tag S) e ≠ 0 := by
  have hs := g.hit_part ht
  rcases mem_union.mp ht with ha|ha
  · obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    refine ⟨e,he,?_⟩
    have hd := g.min_noloop h he
    simp [jump,tag,g.eq_of_in_part hs,hd]
  · obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    refine ⟨e,he,?_⟩
    have hd := g.min_noloop h he
    simp [jump,tag,g.eq_of_in_part hs,Ne.symm hd]

theorem inactive_two (h : g.Minimal P H) (ht : S ∈ g.hit P H)
    (hn : S ∉ g.active P) : 2 ≤ ∑ e ∈ H, g.cap (tag S) e := by
  obtain ⟨e,he,he'⟩ := g.hit_cross h ht
  have hs := g.hit_part ht
  have he2 : ∃ j ∈ H, j ≠ e ∧ g.jump (tag S) j ≠ 0 := by
    by_contra! hu
    obtain ⟨s,hr⟩ := g.routes_of_completion h.serves
    have hw := g.unique_row hr he (g.const_part hs) he' hu
    exact hn (mem_filter.mpr ⟨hs,hw ▸ g.min_used h hr he⟩)
  obtain ⟨j,hj,hne,hj'⟩ := he2
  have sub : ({e,j} : Finset E) ⊆ H := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  have hh := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => g.cap_nn (tag S) i)
  have hh' : (∑ i ∈ ({e,j} : Finset E), g.cap (tag S) i) = 2 := by
    simp [cap,Ne.symm hne,he',hj']
    norm_num
  exact hh' ▸ hh

theorem load_by_ends (P : Finset E) (e : E) :
    g.load P e ≤ (if g.block P (g.ends e).1 ∈ g.active P then 1 else 0) +
      (if g.block P (g.ends e).2 ∈ g.active P then 1 else 0) := by
  let val := fun (S : Finset V) (v : V) => if S=g.block P v then (1:ℚ) else 0
  have hv : ∀ v, (∑ S ∈ g.active P, val S v) =
      if g.block P v ∈ g.active P then 1 else 0 := by
    intro v
    simp [val]
  rw [← hv,← hv,← sum_add_distrib]
  apply sum_le_sum
  intro S hs
  simp only [cap,jump,tag,g.eq_of_in_part (mem_filter.mp hs).1,val]
  split_ifs <;> norm_num at *

theorem load_two (P : Finset E) (e : E) : g.load P e ≤ 2 := by
  apply (g.load_by_ends P e).trans
  split_ifs <;> norm_num


theorem load_plus_quiet (h : g.Minimal B H) (P : Finset E) {e : E} (he : e ∈ H) :
    g.load P e + ∑ S ∈ g.hit B H \ g.awake P B, g.cap (tag S) e ≤ 2 := by
  let Z := g.hit B H \ g.awake P B
  have eq : ∑ S ∈ Z, g.cap (tag S) e =
      (if g.block B (g.ends e).1 ∈ Z then 1 else 0) +
      (if g.block B (g.ends e).2 ∈ Z then 1 else 0) := by
    rw [sum_congr rfl (fun S (hs : S ∈ Z) => g.edge_hit h he
      (g.hit_part (mem_sdiff.mp hs).1)),sum_add_distrib]
    simp
  have single (x : V) :
      (if g.block P x ∈ g.active P then (1:ℚ) else 0) +
      (if g.block B x ∈ Z then 1 else 0) ≤ 1 := by
    by_cases hx : g.block P x ∈ g.active P
    · have hn : g.block B x ∉ Z := fun hm => (mem_sdiff.mp hm).2 (g.awake_hit hx B)
      simp [hx,hn]
    · rw [ite_eq_right hx]
      split <;> norm_num
  rw [eq]
  linarith only [single (g.ends e).1, single (g.ends e).2, g.load_by_ends P e]

/-- Pointwise replay estimate, including an arbitrary earlier trial purchase.
B may already have coalesced many of the old active components of P. -/
theorem degree_bound (hpb : P ⊆ B) (h : g.Minimal B H) :
    ∑ e ∈ H, g.load P e ≤ 2 * ((g.awake P B).card:ℚ) := by
  let Z := g.hit B H \ g.awake P B
  have htotal := sum_le_sum (s:=H) (fun _ he => g.load_plus_quiet h P he)
  rw [sum_add_distrib,sum_comm (s:=H) (t:=Z),sum_const,nsmul_eq_mul] at htotal
  have hlow : ∑ _S ∈ Z, (2:ℚ) ≤ ∑ S ∈ Z, ∑ e ∈ H, g.cap (tag S) e := by
    apply sum_le_sum
    intro S hs
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hs
    exact g.inactive_two h h1 (fun ha => h2 (g.awake_contains hpb ha))
  rw [sum_const,nsmul_eq_mul] at hlow
  have hsize : H.card ≤ Z.card + (g.awake P B).card := by
    have hcard := card_sdiff_add_card_inter (g.hit B H) (g.awake P B)
    have hc := card_le_card (inter_subset_right (s₁:=g.hit B H) (s₂:=g.awake P B))
    have hl := g.hit_bound h
    unfold Z
    omega
  have hs : (H.card:ℚ) ≤ Z.card + ((g.awake P B).card:ℚ) := by exact_mod_cast hsize
  linarith only [htotal,hlow,hs]

theorem original_degree (h : g.Minimal P H) :
    ∑ e ∈ H, g.load P e ≤ 2 * ((g.active P).card:ℚ) := by
  simpa only [awake_self] using g.degree_bound (Subset.refl P) h

end
end R67.Net
