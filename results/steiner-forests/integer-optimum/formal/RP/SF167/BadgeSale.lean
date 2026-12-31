import RP.SF167.BadgeMenu
import RP.SF167.Pooling
namespace R67.Bid
open Finset
noncomputable section
open scoped Classical
variable {V E D I : Type} [Fintype D] [DecidableEq E] [DecidableEq D] [DecidableEq I]
    {g : Net V E D} {P : Finset E} {x : Bid E D} {H L : Finset (Mask D)}
    {b : Mask D → Finset (Mask D)}

def enlarged (b : Mask D → Finset (Mask D)) (x : Bid E D) := x.narrow (x.claim.biUnion b)

structure Auth (g : Net V E D) (P : Finset E) (b : Mask D → Finset (Mask D)) (x : Bid E D) :
    Prop where
  unit : ∀ w ∈ x.masks, ∃ d, w=Port.unitName d
  cert : certified g P (enlarged b x)

omit [DecidableEq E] in
theorem Auth.basic (ha : Auth g P b x) (hb : ∀ i,i ∈ b i) :
    certified g P x :=
  ⟨ha.cert.1,ha.cert.2.sub (rows_mono id
    (show x.claim ⊆ x.claim.biUnion b from fun i h => mem_biUnion.mpr ⟨i,h,hb i⟩))⟩

omit [DecidableEq E] in
theorem Auth.weaken (ha : Auth g P b x) (hl : L ⊆ x.claim) : Auth g P b (x.narrow L) :=
  ⟨ha.unit,reduce ha.cert (biUnion_subset_biUnion_of_subset_left b hl)⟩

theorem true_mark {F : Finset E} {A : Finset D}
    (ht : Port.Resolves A (L.biUnion b))
    (hw : ∀ d ∈ A,g.walk (P ∪ F) (g.ask d).1 (g.ask d).2) :
    Auth g P b (Port.onNames F A L) := by
  refine ⟨?_,ht.material hw⟩
  intro w hw
  obtain ⟨d,_,hd⟩ := mem_image.mp hw
  exact ⟨d,hd.symm⟩

omit [DecidableEq E] in
theorem Auth.inherited (ha : Auth g P b x) (hb : ∀ i,∀ j ∈ b i,R67.Badge.part j i)
    {i j : Mask D} (hj : j ∈ b i) (hs : x.seen j) : x.seen i := by
  obtain ⟨w,hm,hw⟩ := hs
  obtain ⟨d,rfl⟩ := ha.unit w hm
  rw [Port.at_name] at hw
  exact ⟨_,hm,by rw [Port.at_name];exact hb _ _ hj d hw⟩

theorem auth_batch (a : I → Bid E D) (A : Finset I)
    (ha : ∀ i ∈ A,Auth g P b (a i)) (hb : ∀ i,∀ j ∈ b i,R67.Badge.part j i) :
    Auth g P b (secure a A) := by
  let z := fun i => enlarged b ((a i).narrow (safe a A i))
  have he : enlarged b (secure a A)=pool z A := by
    have eq : (secure a A).claim.biUnion b= A.biUnion (fun i => (safe a A i).biUnion b) := by
      ext t
      simp only [secure,pool,narrow,mem_biUnion]
      constructor
      · rintro ⟨i,⟨j,hj,hi⟩,ht⟩
        exact ⟨j,hj,i,hi,ht⟩
      rintro ⟨j,hj,i,hi,ht⟩
      exact ⟨i,⟨j,hj,hi⟩,ht⟩
    unfold enlarged
    rw [eq]
    rfl
  constructor
  · intro w hw
    obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hw
    exact (ha i hi).unit _ hw
  rw [he]
  apply pool_certified
  · exact fun i hi => ((ha i hi).weaken (safe_subset a A i)).cert
  intro i hi j _ ne k hk hs
  obtain ⟨l,hl,hk⟩ := mem_biUnion.mp hk
  exact (mem_filter.mp hl).2 i hi ne ((ha i hi).inherited hb hk hs)

end
end R67.Bid
