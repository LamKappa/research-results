import RP.SF167.ChainTrace
namespace R67.Hierarchy
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq V]
    {A H S G K R : Finset (Finset V)} {X Y : Finset V} {x : V}


variable {g : Net V E D}
def vector (g : Net V E D) (X : Finset V) : Mask D :=
  g.sig (Net.tag X)

def EqualOnNames (g : Net V E D) (H : Finset (Finset V)) (v : Finset V → Bit) :=
  ∀ d, (∑ X ∈ along H (g.ask d).1,v X) = ∑ X ∈ along H (g.ask d).2,v X

theorem relation (v : Finset V → Bit) :
    (∑ X ∈ H,v X • vector g X)=0 ↔ EqualOnNames g H v := by
  have eq (d : D) : (∑ X ∈ H,v X • vector g X) d =
      (∑ X ∈ along H (g.ask d).1,v X) - ∑ X ∈ along H (g.ask d).2,v X := by
    rw [sum_apply]
    simp only [along,sum_filter,Pi.smul_apply,smul_eq_mul,vector,Net.sig,Net.tag,
       mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib]
  constructor
  · intro h d
    exact sub_eq_zero.mp ((eq d).symm.trans (congrFun h d))
  intro h
  funext d
  rw [eq]
  exact sub_eq_zero.mpr (h d)

abbrev Paint (g : Net V E D) (H : Finset (Finset V)) :=
  {v : Finset V → Bit // EqualOnNames g H v}
def tone (g : Net V E D) (H R : Finset (Finset V)) :=
  fun a : Paint g H => ∑ X ∈ R,a.val X
def delta (g : Net V E D) (H : Finset (Finset V))
    (t : (Paint g H → Bit) → Bit) := diff H (fun R => t (tone g H R))

theorem preserve (hl : laminar H) (t : (Paint g H → Bit) → Bit) :
    (∑ X ∈ H,delta g H t X • vector g X)=0 := by
  rw [relation]
  intro d
  have hc : tone g H (along H (g.ask d).1) = tone g H (along H (g.ask d).2) := by
    funext a
    exact a.property d
  unfold delta
  rw [walk_sum hl,walk_sum hl,hc]

theorem tone_diff (hX : X ∈ H) (v : Paint g H) :
    v.val X=tone g H (below H X) v-tone g H (above H X) v := by
  have eq : below H X=insert X (above H X) := by
    ext Y
    rw [below,above,mem_filter,mem_insert,mem_filter]
    constructor
    · rintro ⟨hy,hs⟩
      by_cases he : Y=X
      · exact .inl he
      exact .inr ⟨hy,Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm he⟩⟩
    rintro (rfl|⟨hy,h⟩)
    · exact ⟨hX,Subset.rfl⟩
    exact ⟨hy,h.1⟩
  have hn : X ∉ above H X := fun h => (mem_filter.mp h).2.2 Subset.rfl
  unfold tone
  rw [eq,sum_insert hn,add_sub_cancel_right]

theorem forward (hd : Disjoint A G)
    (hl : laminar (A ∪ G)) (t : (Paint g (A ∪ G) → Bit) → Bit) :
    (fun i : ↥A => delta g (A ∪ G) t i.val) ∈
      (combine (fun i : ↥A => Net.shortRow (vector g) G i.val)).ker := by
  let v := delta g (A ∪ G) t
  apply (Net.shortRelation _ _ _ v).mpr
  have he : ∑ i ∈ A ∪ G,v i • vector g i = 0 := preserve hl t
  rw [sum_union hd] at he
  rw [eq_neg_of_add_eq_zero_left he]
  exact Submodule.neg_mem _ (sum_rows _ _ _)

theorem backward (hd : Disjoint A G)
    (w : ↥A → Bit)
    (hw : w ∈ (combine (fun i : ↥A => Net.shortRow (vector g) G i.val)).ker) :
    ∃ f : Paint g (A ∪ G),∀ X : ↥A, f.val X.val = w X := by
  obtain ⟨v,hv,_⟩ := sum_full A (vector g) w
  rw [← show (fun i : ↥A => v i.val)=w from funext hv] at hw
  obtain ⟨u,hu⟩ := mem_rows_iff.mp
    (Submodule.neg_mem _ ((Net.shortRelation _ _ _ v).mp hw))
  let c (X : Finset V) := if X ∈ A then v X else u X
  have he : ∀ X ∈ A,c X=v X := fun _ hi => ite_eq_left hi
  have he' : ∀ X ∈ G,c X=u X := fun _ hi => ite_eq_right (disjoint_right.mp hd hi)
  have hc : EqualOnNames g (A ∪ G) c := by
    rw [← relation,sum_union hd,
      sum_congr (rfl : A=A) (fun j hj => congrArg (fun x : Bit => x • vector g j) (he j hj)),
      sum_congr (rfl : G=G) (fun j hj => congrArg (fun x : Bit => x • vector g j) (he' j hj)),
      hu,add_neg_cancel]
  exact ⟨⟨c,hc⟩,fun X => (he _ X.property).trans (hv X)⟩

end
end R67.Hierarchy
