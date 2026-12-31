import RP.SF165.Supply.Bias.Quarter
import RP.SF165.Supply.Bias.Public
import RP.SF165.Supply.Bias.Witness
import RP.SF165.Supply.Bias.Skew

/-! The complete ordinary-position code accepts one common law.
Changing the prices of the actual complementary *basic* pairs leaves
the other directions unbiased, with the distinguished mask pinned. -/
namespace R65.Supply.Bias
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open scoped Classical

open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub finalMask)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene.Brief (otherBasic nonSingle singleTime more two_parts mixed)
open R67.Guard (clip clip_eq)
open Ledger (Round Registers stage special)
open Rebate (Hold Fav)

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    {g : Net V E D} {P F : Finset E} {R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j H : Mask D} {I B S : Finset (Mask D)}
    {s₀ : Mask D → ℚ} {τ : ℚ} {L : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {a : Scene g P F h Y T}
    {z : Mask D → Rate.Action} {Z : Finset (TrialID V E)}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}


open Rate.Graph (Code Ends Buddy add_self_cancel)
variable {X : Type} [DecidableEq X] {A : Finset (Finset V)} {G : Ends X ↥A}

def paired (N : Registers a) (J : Finset V) (x : Mask D) :=
  ∃ i ∈ pairs a J,clip (N.names J) i=x

def offset (N : Registers a) (J : Finset V) (x : Mask D) :=
  if h : paired N J x then tilt a J h.choose else 0

def odds (N : Registers a) (J : Finset V) (x : Mask D) :=
  if x=clip (N.names J) (finalMask g P F T J) then 1 else 1/2+offset N J x

theorem offset_at (N : Registers a) (hi : i ∈ pairs a J) :
    offset N J (clip (N.names J) i)=tilt a J i := by
  have hm : paired N J (clip (N.names J) i) := ⟨i,hi,rfl⟩
  rw [offset,dite_eq_left hm]
  exact congrArg (tilt a J) (comparable N (other.mp (mem_filter.mp hm.choose_spec.1).1).2
    (other.mp (mem_filter.mp hi).1).2 hm.choose_spec.2)

theorem offset_basic (N : Registers a) (hi : i ∈ otherBasic a J) :
    offset N J (clip (N.names J) i)=tilt a J i := by
  by_cases hm : i ∈ pairs a J
  · exact offset_at N hm
  have he : ¬paired N J (clip (N.names J) i) := by
    rintro ⟨j,hj,hx⟩
    exact hm (comparable N (other.mp (mem_filter.mp hj).1).2 (other.mp hi).2 hx ▸ hj)
  rw [offset,dite_eq_right he,tilt,ite_eq_right hm]

theorem odds_basic (N : Registers a) (hh : Hold g P F h T J) (hi : i ∈ otherBasic a J) :
    odds N J (clip (N.names J) i)=1/2+tilt a J i := by
  have he : clip (N.names J) i ≠ clip (N.names J) (finalMask g P F T J) :=
    fun h => (other.mp hi).1 (comparable N (other.mp hi).2 (basic_head _ hh) h)
  rw [odds,ite_eq_right he,offset_basic N hi]

theorem odds_bound (N : Registers a) {x : Mask D}
    (hn : x≠clip (N.names J) (finalMask g P F T J)) :
    1/4 ≤ odds N J x ∧ odds N J x ≤ 3/4 := by
  rw [odds,ite_eq_right hn,offset]
  split
  next h => constructor <;> linarith only [tilt_limit a J h.choose]
  norm_num

theorem companion (N : Registers a) {x y : Mask D} (he : x+y=clip (N.names J) (finalMask g P F T J))
    (hi : clip (N.names J) i=x) : clip (N.names J) (twin g P F T J i)=y := by
  rw [twin,map_add,hi,←he,add_self_cancel]

theorem balanced (N : Registers a) {x y : Mask D}
    (he : x+y=clip (N.names J) (finalMask g P F T J)) :
    offset N J x+offset N J y=0 := by
  by_cases hx : paired N J x
  · obtain ⟨i,hi,hx⟩ := hx
    have hy := companion N he hx
    rw [←hx,←hy,offset_at N hi,offset_at N (partners hi),opposite_tilt hi,add_neg_cancel]
  have hy : ¬paired N J y := by
    rintro ⟨i,hi,hl⟩
    exact hx ⟨_,partners hi,companion N ((add_comm ..).trans he) hl⟩
  rw [offset,offset,dite_eq_right hx,dite_eq_right hy,zero_add]

omit prec₀ in
theorem code_appearance
    (he : A.image (Hierarchy.vector (Guard.limited R g))=visible g P h R)
    (hi : i ∈ g.labels P h) (hn : clip R i≠0) :
    ∃ e : ↥A,words g R A e=clip R i := by
  obtain ⟨U,hU,hu⟩ := mem_image.mp (he.symm ▸ appearance hi hn :
    clip R i ∈ A.image (Hierarchy.vector (Guard.limited R g)))
  exact ⟨⟨U,hU⟩,hu⟩

theorem desired (N : Registers a)
    (he : A.image (Hierarchy.vector (Guard.limited (N.names J) g))=visible g P h (N.names J))
    (hc : Code G (words g (N.names J) A))
    {e : ↥A} (ha : words g (N.names J) A e=clip (N.names J) (finalMask g P F T J)) :
    Quarter (words g (N.names J) A) e (fun j => odds N J (words g (N.names J) A j)) := by
  let v := words g (N.names J) A
  have hn (j) (hj : j≠e) : v j≠clip (N.names J) (finalMask g P F T J) :=
    fun h => hj (hc.unique (h.trans ha.symm))
  refine ⟨ite_eq_left ha,fun _ hj => odds_bound N (hn _ hj),?_,?_⟩
  · intro j k h
    obtain ⟨hj,hk,_⟩ := hc.buddy_sep h
    rw [odds,odds,ite_eq_right (hn _ hj),ite_eq_right (hn _ hk)]
    linarith only [balanced N (h.trans ha)]
  intro j hj hno
  have h₀ : ¬paired N J (v j) := by
    rintro ⟨i,hi,hum⟩
    have ht := (mem_filter.mp hi).2
    obtain ⟨k,hk⟩ := code_appearance he (other_label ht) (active N (other.mp ht).2)
    apply hno
    refine ⟨k,?_⟩
    change v j+words g (N.names J) A k=_
    rw [hk,←hum,ha,twin,map_add,add_self_cancel]
  rw [odds,ite_eq_right (hn _ hj),offset,dite_eq_right h₀,add_zero]

end
end R65.Supply.Bias
