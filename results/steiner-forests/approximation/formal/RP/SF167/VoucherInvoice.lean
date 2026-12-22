import RP.SF167.VoucherLoads
namespace R67.Net
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype D] [DecidableEq R]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {m : R → ℚ}
    {part : R → Finset E} {lead : Finset V → Mask D}
    {hist : History E} {K : Mask D → Finset R} {l r : Mask D → Mask D}
    {key : Mask D → D} {x : R → Mask D → ℚ}
    {L C : Finset (Mask D)} {i : R} {j z : Mask D}

namespace Receipts
variable (h : g.GeneralRows P F s Z A U T part m lead K l r)
    (a : g.Receipts P F s Z A U T part K l r hist key x)
    {B H : Finset R}


theorem collect_part {T A : Finset R} (h : T ⊆ A) (f : R → ℚ) :
    (∑ i ∈ A, if i ∈ T then f i else 0) = ∑ i ∈ T,f i := by
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]

include h a in
theorem charges (hh : H ⊆ U) (hb : B ⊆ T)
    (hg : rows s G = rows id (prepaidRows (g.word Z) (checks A x L) l r K H B)) :
    let n := boostRate (g.word Z) (checks A x L) l r K
    (∑ j ∈ L, ∑ i ∈ A,x i j) + (∑ i ∈ H,(Z i).len) +
      (∑ i ∈ B, n i*(Z i).len)/4 ≤
      g.bill (zone F s (rows s G)) + (∑ i ∈ alive B part G s,n i*(Z i).len)/4 := by
  let C := checks A x L
  let w := g.word Z
  intro n
  have hx : ∀ z ∈ C,z ∈ rows s G := by
    rw [hg]
    exact fun z hz => row_mem id (mem_union_left _ (mem_union_left _ hz))
  have hu : ∀ i ∈ H,w i ∈ rows s G := by
    rw [hg]
    exact fun i hi => row_mem id (mem_union_left _ (mem_union_right _ (mem_image_of_mem w hi)))
  have ht : ∀ i ∈ B, settled w C l r K i → w i ∈ rows s G := by
    rw [hg]
    exact fun i hi hs => row_mem id (mem_union_right _ (mem_image_of_mem w (mem_filter.mpr ⟨hi,hs⟩)))
  have hz : alive B part G s ⊆ A := (filter_subset ..).trans (hb.trans h.st)
  have hi := sum_le_sum (s:=A) fun i hi => loads h a hh hb hx hu ht hi
  simp only [sum_add_distrib] at hi
  rw [sum_comm (s:=A) (t:=L),collect_part (hh.trans h.su),collect_part (hb.trans h.st),
    collect_part hz] at hi
  simp only [div_eq_mul_inv,←sum_mul] at hi
  exact hi.trans (add_le_add (charge_rows h.price _) le_rfl)

variable {ι : Type} [Fintype ι] {Q : Finset E} {masks : ι → Mask D}

include h a in
theorem select [Nonempty E] (hf : g.Minimal P F) (hr : g.Routing P F s)
    (hq : ∀ j, g.realizes P Q (masks j))
    (ha : faithful (evalRows masks) (rows id L))
    (shown : ∀ i ∈ A, g.word Z i ∈ g.labels P hist)
    (hkey : ∀ j, j ≠ 0 → j (key j) ≠ 0 ∧ ∀ d, j d ≠ 0 →
       timeOn A (g.word Z) (duration Z) d ≤ timeOn A (g.word Z) (duration Z) (key j)) :
    ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
      g.bill H + (∑ j ∈ L, (letterPay A U T (g.word Z) (duration Z) (fun _ => 4/3)
        key K j + ∑ i ∈ A,x i j)) ≤ g.bill F := by
  let w := g.word Z
  let y := duration Z
  let C := checks A x L
  let n := boostRate w C l r K
  let S := reserveSet A T w y n key K L
  let H := spare (counted U w L) w S key
  let B := spare (counted T w L) w S key
  let P₁ := prepaidRows w C l r K H B
  let G := zone F s (rows id P₁)
  have hY : ∀ i, 0 ≤ y i := fun i => (Z i).pos.le
  have hn : ∀ i, 0 ≤ n i ∧ n i ≤ 4 := fun i =>
    ⟨(by norm_num : (0:ℚ)≤4/3).trans (range w C l r K i).1,(range w C l r K i).2⟩
  have hH : H ⊆ U := spare_subset.trans (filter_subset _ _)
  have hB : B ⊆ T := spare_subset.trans (filter_subset _ _)
  have hG : rows s G = rows id P₁ := twoDescriptions h a hH hB L
  have hl : ∀ i ∈ B ∪ H,w i ∈ L := by
    intro i hi
    rcases mem_union.mp hi with hh|hh <;> exact (mem_filter.mp (mem_filter.mp hh).1).2
  have hP := prepaid h a hH hB hl shown
  have he : Hierarchy.Exposed g P hist (rows s G) := hG.symm ▸ Hierarchy.exposed_of_visible hP.2
  have hs : ∀ j ∈ S,(K j).Nonempty := fun _ hj =>
    reserve_pos h.st (fun i _ => hY i) (fun i _ => (hn i).1) hj
  have hk : ∀ j,(K j).Nonempty → j (key j) ≠ 0 := fun _ hj => (hkey _ (h.present hj)).1
  have hpw : ∀ j ∈ S,l j + r j = j := fun _ hj => h.split _ (hs _ hj)
  have hon : faithful (evalRows masks) (rows (fun i => l i+r i) S ⊔ (rows w B ⊔ rows s G)) := by
    apply ha.sub
    rw [hG]
    refine sup_le ?_ (sup_le ?_ (rows_mono id hP.1))
    · apply rows_le.mpr
      intro i hi
      rw [hpw _ hi]
      exact row_mem id (mem_filter.mp hi).1
    exact rows_le.mpr fun i hi => row_mem id (hl _ (mem_union_left _ hi))
  have hv : ∀ i ∈ S, ∃ d, (l i+r i) d ≠ 0 ∧
      (∀ j ∈ S, j ≠ i → (l j+r j) d = 0) ∧
      ∀ z ∈ rows w B ⊔ rows s G, z d = 0 := by
    intro i hi
    refine ⟨key i,?_,?_,?_⟩
    · rw [hpw _ hi]
      exact hk _ (hs _ hi)
    · intro j hj hne
      rw [hpw _ hj]
      exact two_winners h.st (fun i _ => hY i) (fun i _ => (hn i).1) h.hit hk
        (fun j hj => (hkey j (h.present hj)).2) hj hi hne
    have hw : rows w B ⊔ rows s G ≤ (LinearMap.proj (R:=Bit) (φ:=fun _ : D => Bit) (key i)).ker := by
      rw [hG]
      apply sup_le
      · exact rows_le.mpr fun j hj => (mem_filter.mp hj).2 i hi
      apply rows_le.mpr
      intro v hv
      rcases mem_union.mp hv with he|he
      · rcases mem_union.mp he with he|he
        · exact untangled h a hi he
        obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp hj).2 i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp (mem_filter.mp hj).1).2 i hi
    exact fun _ hz => hw hz
  have hh : ∀ z ∈ C,z ∈ rows s G := by
    rw [hG]
    exact fun z hz => row_mem id (mem_union_left _ (mem_union_left _ hz))
  obtain ⟨R',hsub,hF,hc⟩ := third_invoice hf hr hq h.price
    (show G ⊆ F from filter_subset ..) (h.cn.mono hB) (hB.trans h.st)
    he (fun i hi => shown _ (h.st (hB hi))) n (fun _ hi => unraised a hh hi)
    S l r K (fun i _ => (h.hit i).trans (filter_subset ..)) (fun i _ => h.side i) hv hon
  have hz := charges h a hH hB hG
  have hp := Tier.full_conflicts key K L h.su h.st h.dis (fun i _ => hY i)
    (fun i _ => hn i) hk h.exclusive
  have hu := sum_le_sum (s:=L) fun j _ =>
    (dominates w y key K A U T hY _ n (fun i => (range w C l r K i).1) j).2
  refine ⟨R',hsub,hF,?_⟩
  rw [sum_add_distrib]
  dsimp only [duration] at hp hz
  linarith! only [hu,hp,hz,hc]

end Receipts
end
end R67.Net
