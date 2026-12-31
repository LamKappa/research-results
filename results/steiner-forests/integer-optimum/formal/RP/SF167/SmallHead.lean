import RP.SF167.AuctionBlock
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
variable (a : Scene g P F h Y T)

structure Policy (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) where
  shrink : Finset V → Prop
  name : Finset V → D
  real : ∀ J,shrink J → finalMask g P F T J (name J)≠0

variable [DecidableEq D] (b₀ : Policy g P F T)

def desks (J : Finset V) :=
  if b₀.shrink J then {b₀.name J} else a.pivot J
def respects (i : Mask D) :=
  ∀ J ∈ owners g P F i, b₀.shrink J → 1<g.x P h i ∧
    g.isolate P F J i=finalMask g P F T J
def take (Q : Finset (Finset V)) :=
  (a.display Q).filter fun i => respects (h:=h) b₀ i

omit [DecidableEq D] in
theorem desk_length (J : Finset V) : (a.desks b₀ J).card ≤ a.cap J := by
  unfold desks
  split
  · rw [card_singleton];exact (show 1≤baseRank from le_trans (by decide : 1≤2) two_le).trans (a.low J)
  exact (a.basis J).length

omit [DecidableEq D] in
theorem desk_owner (hd : d ∈ a.desks b₀ J) : g.target P F d = J := by
  unfold desks at hd
  split at hd
  next ht =>
    rw [mem_singleton] at hd
    rw [hd]
    exact (last_iff.mp (b₀.real _ ht)).1
  exact (a.basis J).owns d hd

omit [DecidableEq D] in
theorem thin_rule (hi : i ∈ a.take b₀ Q) (hj : j ∈ Parcel.rights g P h i)
    (hJ : J ∈ owners g P F j) (hs : b₀.shrink J) :
    g.isolate P F J j=finalMask g P F T J := by
  obtain ⟨hx,he⟩ := (mem_filter.mp hi).2 J (ownership_sub hj hJ) hs
  rw [Parcel.rights,Badge.only_main hx,mem_singleton] at hj
  exact hj.symm ▸ he

omit [DecidableEq D] in
theorem takes (hi : i ∈ a.take b₀ Q) :
    i ∈ g.labels P h ∧ a.reliable i ∧ owners g P F i ⊆ Q :=
  mem_filter.mp (mem_filter.mp hi).1

omit [DecidableEq D] in
theorem short_pin (hi : i ∈ a.take b₀ Q) (hj : j ∈ Parcel.rights g P h i)
    (hs : b₀.shrink J) (hd : g.target P F d=J) :
    j d=j (b₀.name J)*finalMask g P F T J d := by
  have he := b₀.real J hs
  have hx := (last_iff.mp he).1
  by_cases hJ : J ∈ owners g P F j
  · have hm := a.thin_rule b₀ hi hj hJ hs
    have ht : j (b₀.name J)=1 := by
      have hf := congrFun hm (b₀.name J)
      rw [(bit_cases _).resolve_left he] at hf
      simpa [Net.isolate,hx] using hf
    rw [ht,one_mul,←hm]
    simp [Net.isolate,hd]
  have hz (d : D) (hd : g.target P F d=J) : j d = 0 :=
    Classical.byContradiction fun he => hJ (owner_iff.mpr ⟨d,he,hd⟩)
  rw [hz _ hd,hz _ hx,zero_mul]

omit [DecidableEq D] in
theorem short_sum (hs : b₀.shrink J) (hd : g.target P F d=J)
    (hx : σ ∈ rows id ((a.take b₀ Q).biUnion (Parcel.rights g P h))) :
    σ d=σ (b₀.name J)*finalMask g P F T J d := by
  obtain ⟨v,rfl⟩ := mem_rows_iff.mp hx
  rw [sum_apply,sum_apply,sum_mul]
  apply sum_congr rfl
  intro j hj
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  simp only [Pi.smul_apply,id_eq,smul_eq_mul]
  rw [a.short_pin b₀ hi hj hs hd,mul_assoc]

omit [DecidableEq D] in
theorem maybe_member {J : Finset V}
    (h : J ∈ owners g P F j → timely g P F T a.cap J j) :
    j ∈ present g P F T a.cap J := mem_filter.mpr ⟨mem_univ _,h⟩

theorem jointly (Q : Finset (Finset V)) : Port.Resolves (Q.biUnion (a.desks b₀))
    ((a.take b₀ Q).biUnion (Parcel.rights g P h)) := by
  intro σ hs h0
  funext d
  let J := g.target P F d
  by_cases hJ : J ∈ Q
  · by_cases hsh : b₀.shrink J
    · have hx := a.short_sum b₀ hsh (rfl : g.target P F d=J) hs
      have he : b₀.name J ∈ Q.biUnion (a.desks b₀) :=
        mem_biUnion.mpr ⟨J,hJ,by simp [desks,hsh]⟩
      rw [hx,h0 _ he,zero_mul];rfl
    have ht : σ ∈ rows id (present g P F T a.cap J) := by
      refine rows_mono id ?_ hs
      intro j hj
      obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
      exact a.maybe_member (fun hj' => a.extend_known (a.takes b₀ hi).2.1 hj J hj')
    apply (a.basis J).detects _ ht _ d rfl
    intro d' hd'
    apply h0
    refine mem_biUnion.mpr ⟨J,hJ,?_⟩
    rw [desks,ite_eq_right hsh]
    exact hd'
  have hh : rows id ((a.take b₀ Q).biUnion (Parcel.rights g P h)) ≤ freePart g P F J := by
    apply rows_le.mpr
    intro j hj d hd
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    by_contra hn
    exact hJ ((a.takes b₀ hi).2.2 (ownership_sub hj (owner_iff.mpr ⟨d,hn,hd⟩)))
  exact hh hs d rfl
end Scene

end Season
end Era
end
end R67
