import RP.SF165.Supply.Campaign

/-! Refresh unclaimed replacement witnesses between consecutive waves.
The packet of a chosen row is never changed. At the end the source and
the transportation are both those of the same last wave. -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net
open scoped Classical

variable {V E D ι : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype E] [DecidableEq ι] [DecidableEq D] {g : Net V E D}
    {ids Z J B : Finset ι} {A : Finset D} {X : Finset V} {f f' : ι → Pouch D}
    {y b u : ι → ℚ} {M T d R γ : ℚ} {r n : ℕ}
    {root : Finset E} {levels : Finset ℚ} {q : Rack V E}

omit [DecidableEq ι] in
theorem same_packet (he : ∀ i ∈ Z,f i = f' i) :
    Pouch.collected f Z = Pouch.collected f' Z :=
  biUnion_congr rfl fun i hi => congrArg Pouch.items (he i hi)

omit [DecidableEq D] [DecidableEq ι] in
theorem same_wiring (he : ∀ i ∈ Z,f i = f' i)
    (hw : g.Woven root X levels q (tips Z) (g.endsAt f) (twice y) (twice b) d R M T r) :
    g.Woven root X levels q (tips Z) (g.endsAt f') (twice y) (twice b) d R M T r := by
  have hem (t : ℚ) (j : ι × Arm) (hj : j ∈ binAt (twice b) (tips Z) t) :
      g.endsAt f j = g.endsAt f' j := by
    have ht := tip_iff.mp (bin_iff.mp hj).1
    unfold endsAt
    rw [he _ ht]
  have hu (t : ℚ) :
      (binAt (twice b) (tips Z) t).image (g.endsAt f) =
      (binAt (twice b) (tips Z) t).image (g.endsAt f') := image_congr (hem t)
  refine ⟨hw.stack,?_,?_,hw.near⟩
  · intro t ht
    have h := hw.fits t ht
    refine ⟨h.size,(hu t) ▸ h.listed,h.serves,?_⟩
    obtain ⟨W,hh,hs⟩ := h.charged
    refine ⟨W,?_,hs⟩
    intro j hj
    rw [←hem t _ hj]
    exact hh j hj
  intro t ht
  unfold linkedUp
  rw [←hu t]
  exact hw.reached t ht

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq D] [DecidableEq ι] in
theorem same_density (he : ∀ i ∈ Z,f i = f' i)
    (hw : g.Density root levels q Z f y b M T r) :
    g.Density root levels q Z f' y b M T r := by
  intro t ht U c
  have eq : g.here f Z b t U c = g.here f' Z b t U c := by
    apply filter_congr
    intro i hi
    simp only [entered,endsAt,he i hi]
  unfold labelsHere
  rw [←eq]
  exact hw t ht U c

namespace Source
variable {a : Source g f A ids y M T} {a' : Source g f' A ids y M T}

theorem Record.refresh (hw : a.Record J root X levels b d R r q B)
    (he : ∀ i ∈ J ∪ B,f i=f' i)
    (hg : a.goods (J ∪ B)=a'.goods (J ∪ B)) : a'.Record J root X levels b d R r q B := by
  have he' (i) (hi : i ∈ B) := he i (mem_union_right _ hi)
  refine ⟨?_,same_wiring he' hw.form,same_density he' hw.density,?_,hw.clock⟩
  · unfold based
    rw [←same_packet he,←hg]
    exact hw.held
  rw [←hg]
  exact hw.paid

/-- A state may choose its packet only at IDs authorized in the comparison.
Changing a state preserves the goods already in use. -/
structure Family (g : Net V E D) (A : Finset D) (ids : Finset ι) (y u : ι → ℚ)
    (M T : ℚ) (State : Type) where
  packet : State → ι → Pouch D
  sheet : ∀ s, Source g (packet s) A ids y M T
  first : State
  consistent : State → Finset ι → Prop
  refresh : ∀ s, ∀ I ⊆ ids,∃ s', consistent s' I ∧
    (∀ i ∈ I,packet s i=packet s' i) ∧ (sheet s).goods I=(sheet s').goods I
  receipt : State → Finset ι → ℚ
  earns : ∀ s,(sheet s).Earns u (receipt s)

namespace Family
variable {State : Type} (a : Family g A ids y u M T State)

def Stopped (J Z : Finset ι) (root : Finset E) (X : Finset V) (levels : Finset ℚ)
    (b : ι → ℚ) (d R : ℚ) (n : ℕ) :=
  ∃ s, (∀ i ∈ J,a.packet a.first i=a.packet s i) ∧
    ∃ r ≤ n,∃ q B,B ⊆ Z ∧ a.consistent s (J ∪ B) ∧
    (a.sheet s).Record J root X levels b d R r q B ∧
    (a.sheet s).stops J Z B (raw root levels q)

theorem iterate [Nonempty V] (hl : Limits M d γ n) (hs : SideScale Z y b levels γ)
    (hz : Z ⊆ ids) (hJ : J ⊆ ids) (m : ℕ) {s : State}
    (h : (a.sheet s).Record J root X levels b d R r q B)
    (hf : ∀ i ∈ J,a.packet a.first i=a.packet s i)
    (hprev : B ⊆ Z) (hr : m+r=n) :
    a.Stopped J Z root X levels b d R n := by
  induction m generalizing s r q B with
  | zero =>
    obtain ⟨w,hgood,he,hg⟩ := a.refresh s _ (union_subset hJ (hprev.trans hz))
    have hw := h.refresh he hg
    refine ⟨w,fun i hi => (hf i hi).trans (he _ (mem_union_left _ hi)),r,by omega,
      q,B,hprev,hgood,hw,?_⟩
    by_contra hn
    have := hw.heavy hl hz hprev hn
    omega
  | succ m ih =>
    obtain ⟨w,hgood,he,hg⟩ := a.refresh s _ (union_subset hJ (hprev.trans hz))
    have hw := h.refresh he hg
    have hnew (i) (hi : i ∈ J) := (hf i hi).trans (he _ (mem_union_left _ hi))
    by_cases hp : (a.sheet w).stops J Z B (raw root levels q)
    · exact ⟨w,hnew,r,by omega,q,B,hprev,hgood,hw,hp⟩
    obtain ⟨q',B',hb',hw'⟩ := hw.advance hl (by omega) hs hz hJ hprev hp
    exact ih hw' hnew hb' (by omega)

def fixed (J : Finset ι) := A ∪ Pouch.collected (a.packet a.first) J

theorem offer [Nonempty V] (hl : Limits M d γ n)
    (hs : SideScale Z y b levels γ) (hz : Z ⊆ ids) (hj : J ⊆ ids) (hd : Disjoint J Z)
    (hR : 0<R) (hbudget : (2*d*R)*(g.important (a.fixed J)).card ≤ T)
    (hfree : ∑ i ∈ ids \ (J ∪ Z),y i ≤ 2*prec*T) :
    ∃ s,∃ B ⊆ Z, a.consistent s (J ∪ B) ∧ ∃ root q,
      Drawing g (a.packet s) y b B (a.fixed J) levels M d R n root q ∧
      netDebit u T root levels q B g ≤ a.receipt s (J ∪ B) + ∑ i ∈ J,u i := by
  let a₀ := a.sheet a.first
  obtain ⟨root,h₀,h₁,_⟩ := g.raw_core (a₀.on _ hj) hl.boost hR
  have h2 : d*R<2*d*R := by linarith only [mul_pos (zero_lt_one.trans_le hl.boost) hR]
  unfold fixed at hbudget
  have hb : d*g.bill (root \ a₀.goods J) ≤ 2*T :=
    h₁.trans (by linarith only [hbudget,a₀.cost _ hj])
  have hi := a₀.first_wave (a₀.initial J) (h₀.shield h2) hb levels b
  obtain ⟨s,_,r,hr,q,B,hs',hv,h,hstop⟩ :=
    a.iterate hl hs hz hj n hi (fun _ _ => rfl) (empty_subset _) (by omega)
  exact ⟨s,B,hs',hv,_,_,⟨h₀.on,r,hr,h.form,h.density⟩,h.score hl hr hs' hz hj hd hstop hfree (a.earns s)⟩

end Family
end Source
end
end R65.Supply.Net
