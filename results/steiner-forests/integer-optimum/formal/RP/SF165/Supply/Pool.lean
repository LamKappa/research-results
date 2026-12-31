import RP.SF165.Supply.Purse
import RP.SF167.Surplus

/-! Sum arbitrary subgroups of one fixed partition. Net credits are
nonnegative for every row, including those not selected. The loss in
turning net back into gross is paid only once on the desired row set. -/
namespace R65.Supply.Period
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene (Partition together)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)
open R65.Supply.Pins (Ordinary Credit Denied span fullDues capital purse gross)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j : Mask D} {I B S : Finset (Mask D)}
    {s : Mask D → ℚ} {τ v : ℚ} {b : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {N : Finset V → Finset D} {Q : Partition V}
    {z : Mask D → Rate.Action} {O : Finset (Finset V)}

open R67.Era.Season.Scene.Brief (withinOwners switchable add_private incomeKnown)
open R67.Era.Season.Scene (bi_cost)
open R67.Era.Docket (Grouped)
variable {X : Finset (Finset V)} {b₀ : Mask D → ℚ} {W κ : Finset V → ℚ}

def reward (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (i : Mask D) :=
  s i * g.publicTime P h i

def netPay (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ) (i : Mask D) :=
  max 0 (reward g P h s i - τ/Cfg.phys)

def fee (g : Net V E D) (P : Finset E) (h : History E) (τ : ℚ) :=
  (g.labels P h).card * τ / Cfg.phys

structure Limit (g : Net V E D) (P : Finset E) (h : History E) (N : Finset V → Finset D)
    (b₀ : Mask D → ℚ) (W : Finset V → ℚ) : Prop where
  nn : ∀ i,0 ≤ b₀ i
  compare : ∀ O : Finset (Finset V),O.card ≤ Grades.groups Grades.seats →
    ∀ B ⊆ g.labels P h,Port.Resolves (O.biUnion N) B → (∑ i ∈ B,b₀ i) ≤ ∑ J ∈ O,W J

section
omit [QCode V] [QCode E] [QCode D] prec₀

omit [DecidableEq D] in
theorem restore (hi : I ⊆ g.labels P h) (hτ : 0≤τ) :
    (∑ i ∈ I,reward g P h s i) ≤ (∑ i ∈ I,netPay g P h s τ i) + fee g P h τ := by
  have hx : (∑ i ∈ I,(reward g P h s i-τ/Cfg.phys)) ≤ ∑ i ∈ I,netPay g P h s τ i :=
    sum_le_sum fun _ _ => le_max_right .. 
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_div_assoc] at hx
  exact (sub_le_iff_le_add.mp hx).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hi)) hτ) phys_pos.le))

omit [DecidableEq D] in
theorem net_le (hs : Stated g P h s) (hτ : 0≤τ) (hi : i ∈ g.labels P h) :
    netPay g P h s τ i ≤ reward g P h s i :=
  max_le (mul_nonneg (hs i hi).1 (g.public_nn ..)) (sub_le_self _ (div_nonneg hτ phys_pos.le))

omit [DecidableEq D] in
theorem paid {x : ℚ} (g : Net V E D) (P : Finset E) (h : History E)
    (s : Mask D → ℚ) (τ : ℚ) (B : Finset (Mask D)) :
    let M := B.filter fun i => 0 < reward g P h s i-τ/Cfg.phys
    (∑ i ∈ B,x*netPay g P h s τ i) = x*(gross g P h s M - M.card*τ/Cfg.phys) := by
  intro M
  rw [←mul_sum]
  apply congrArg (x*·)
  have h₁ : (∑ i ∈ M,(reward g P h s i-τ/Cfg.phys)) =
      gross g P h s M-M.card*τ/Cfg.phys := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_div_assoc]
    rfl
  rw [←h₁]
  change _ = ∑ i ∈ B.filter (fun i => 0 < reward g P h s i-τ/Cfg.phys),
    (reward g P h s i-τ/Cfg.phys)
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  unfold netPay
  split
  next he => exact max_eq_right he.le
  next he => exact max_eq_left (le_of_not_gt he)

theorem Limit.grouped (hL : Limit g P h N b₀ W)
    (hQ : Grouped V (Grades.groups Grades.seats) Q) (O : Finset (Finset V))
    (M : Finset (Finset V) → Finset (Mask D))
    (hm : ∀ S ∈ Q,M S ⊆ g.labels P h)
    (hv : ∀ S ∈ Q, Port.Resolves ((S ∩ O).biUnion N) (M S))
    (hu : I ⊆ Q.biUnion M) :
    (∑ i ∈ I,b₀ i) ≤ ∑ J ∈ O,W J := by
  have h₁ := (sum_le_sum_of_subset_of_nonneg (f:=b₀) hu (fun _ _ _ => hL.nn _)).trans
    (bi_cost _ hL.nn M Q)
  have h₂ := sum_le_sum (s:=Q) fun S hs => hL.compare _
    ((card_le_card (show S ∩ O ⊆ S from inter_subset_left)).trans (hQ.small S hs))
    _ (hm S hs) (hv S hs)
  refine (h₁.trans h₂).trans_eq ?_
  have he := hQ.add fun J => if J ∈ O then W J else 0
  simpa only [←sum_filter,filter_mem_eq_inter,univ_inter] using he

end

section
omit [QCode V] [QCode E] [QCode D]

theorem Limit.make (hτ : 0 ≤ τ) {x : ℚ} (hx : 0≤x)
    (he : ∀ O : Finset (Finset V),O.card ≤ Grades.groups Grades.seats →
      ∀ B ⊆ g.labels P h,Port.Resolves (O.biUnion N) B →
        x*gross g P h s B + (∑ J ∈ O,κ J) ≤
          x*((∑ J ∈ O,capital c J τ)+B.card*τ/Cfg.phys)) :
    Limit g P h N (fun i => x*netPay g P h s τ i) (fun J => x*purse c J τ-κ J) := by
  refine ⟨fun _ => mul_nonneg hx (le_max_left ..),?_⟩
  intro O hO B hb hm
  let M := B.filter fun i => 0 < reward g P h s i-τ/Cfg.phys
  have hM : M ⊆ B := filter_subset ..
  have hu := he O hO M (hM.trans hb) (fun _ hz => hm _ (rows_mono id hM hz))
  have h₁ := mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=O) (fun J _ => Pins.capital_le c J hτ)) hx
  rw [paid,sum_sub_distrib,←mul_sum]
  change x*(gross g P h s M-M.card*τ/Cfg.phys) ≤ _
  rw [mul_add] at hu
  rw [mul_sub]
  linarith only [hu,h₁]

theorem network (c : Scene g P F h Y T) (hp : ∀ J,c.pivot J ⊆ N J)
    (hi : ∀ i ∈ I,c.known i ∧ owners g P F i ⊆ O) :
    Port.Resolves (O.biUnion N) I := by
  intro z hz h₀
  funext d
  let J := g.target P F d
  by_cases hJ : J ∈ O
  · have ht : z ∈ rows id (Era.Season.present g P F T c.cap J) :=
      rows_mono id (fun i hi' => c.maybe_member ((hi i hi').1 J)) hz
    apply (c.basis J).detects _ ht _ d rfl
    exact fun d' hd' => h₀ _ (mem_biUnion.mpr ⟨J,hJ,hp J hd'⟩)
  have hx : rows id I ≤ Era.freePart g P F J := by
    apply rows_le.mpr
    intro i hi' x hx
    by_contra hn
    exact hJ ((hi i hi').2 (owner_iff.mpr ⟨x,hn,hx⟩))
  exact hx hz d rfl

theorem Limit.known (hL : Limit g P h N b₀ W) (hp : ∀ J,c.pivot J ⊆ N J)
    (hQ : Grouped V (Grades.groups Grades.seats) Q) (O : Finset (Finset V))
    (hi : I ⊆ withinOwners c Q) (ho : ∀ i ∈ I,owners g P F i ⊆ O) :
    (∑ i ∈ I,b₀ i) ≤ ∑ J ∈ O,W J := by
  let M := fun S : Finset (Finset V) => I.filter fun i => owners g P F i ⊆ S
  apply hL.grouped hQ O M
  · exact fun _ _ _ h => (mem_filter.mp (hi (mem_filter.mp h).1)).1
  · intro S _
    apply network c hp
    intro i h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp (hi h₁)).2.1,subset_inter h₂ (ho _ h₁)⟩
  intro i h
  obtain ⟨S,hS,hh⟩ := (mem_filter.mp (hi h)).2.2
  exact mem_biUnion.mpr ⟨_,hS,mem_filter.mpr ⟨h,hh⟩⟩

end
end
end R65.Supply.Period
