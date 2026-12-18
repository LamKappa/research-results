import RP.SF85.Recovery
namespace R85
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
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)

def part (i : Mask D) := (v.result i).v
def back (i : Mask D) := (v.result i).t
def heads (a : Scene g P F h Y T) := g.chosenMark P F a.paths (finalMask g P F T)
def offset (g : Net V E D) (P : Finset E) (h : History E) (i : Mask D) :=
  Rates.decay (g.x P h i)

def tau (i : Mask D) :=
  if (owners g P F i).card=2 then v.back i else 0

def splitFee (a : Scene g P F h Y T) (l : V → Bit) :=
  if 2 ≤ g.width F l ∧ Set.InjOn (g.owner P F) (g.crossingSet F l)
    then (if ∃ e ∈ g.crossingSet F l,a.paths e ∈ Parcel.rights g P h (g.sig l)
          then (4:ℚ) else Wide.bonus
           (4*(1/(1+2*((g.crossingSet F l \ heads a).card:ℚ)))))/4
    else 0

def firstPart (g : Net V E D) (F : Finset E) (l : V → Bit) : ℚ :=
  if g.onlyOne F l then 1 else 0
def secondPart (g : Net V E D) (P F : Finset E) (l : V → Bit) : ℚ :=
  if ∃ x y, g.Two P F l x y then 1 else 0

def rebateAt (l : V → Bit) :=
  let i := g.sig l
  v.part i * firstPart g F l +
    (v.part i - v.tau i)*(splitFee a) l +
    v.tau i*(secondPart g P F l-offset g P h i)

def across (g : Net V E D) (P : Finset E) (h : History E)
    (f : (V → Bit) → ℚ) (i : Mask D) :=
  let Z := (g.records h P 0).get
  ∑ j ∈ fiber univ (g.word Z) i,f (Z j).cut*(Z j).len

theorem tau_range (hi : i ∈ g.labels P h) :
    0 ≤ v.tau i ∧ v.tau i ≤ v.part i := by
  unfold tau
  split
  · exact ⟨(v.quote hi).2.2.2.2.1,(v.quote hi).2.2.2.2.2⟩
  · exact ⟨le_rfl,(v.quote hi).1⟩

omit [DecidableEq D] [Fintype E] in
theorem split_nonneg (a : Scene g P F h Y T) (l : V → Bit) : 0 ≤ (splitFee a) l := by
  unfold splitFee
  split
  · split
    · norm_num
    unfold Wide.bonus;positivity
  · exact le_rfl

omit [DecidableEq D] [Fintype E] in
theorem freq_bound (a : Scene g P F h Y T) (hi : i ∈ g.labels P h) :
    g.fee (g.records h P 0).get univ i ≤ offset g P h i*g.publicTime P h i := by
  have h1 := Net.exposure_iff.mpr hi
  have h2 := Net.endpoint_pos a.history hi
  rw [offset,Rates.decay]
  by_cases hx : 1<g.x P h i
  · rw [min_eq_right (show 2/g.x P h i-1 ≤ 1 from by rw [sub_le_iff_le_add,div_le_iff₀ (Net.range_x a.history hi).1];linarith only [hx])]
    have he : (2/g.x P h i-1)*g.publicTime P h i =
        2*g.lastVisit P h i-g.publicTime P h i := by
      unfold Net.x
      field_simp
    rw [he]
    unfold Net.fee
    dsimp only
    have ha := Net.activeD_nonempty a.history hi
    let M := g.word (g.records h P 0).get
    let d := Net.duration (g.records h P 0).get
    let S := (Net.activeD i).image (fun d' => timeOn univ M d d')
    have hs : S.Nonempty := ha.image _
    change (if hh : S.Nonempty then min _ (S.max' hh-_) else _) ≤ _
    rw [dite_eq_left hs]
    apply (min_le_right ..).trans
    refine sub_le_sub ?_ le_rfl
    obtain ⟨d',hd,hvd⟩ := mem_image.mp (max'_mem S hs)
    rw [← hvd]
    exact (g.cumulative a.history d').trans_le (mul_le_mul_of_nonneg_left
      (Net.after_user (mem_filter.mp hd).2) (by norm_num))
  next =>
    rw [show min 1 (2/g.x P h i-1)=1 from Rates.decay_low (Net.range_x a.history hi).1 (le_of_not_gt hx),one_mul]
    exact ((g.fee_spec _ _).2 i).2

omit tune [DecidableEq D] [Fintype E] in
theorem single_mass (P F : Finset E) (h : History E) (i : Mask D) (g : Net V E D) :
    across g P h (firstPart g F) i =
      g.exposure (g.records h P 0).get
        (g.singles F (g.records h P 0).get univ) i := by
  simp only [across,firstPart,Net.exposure,ite_mul,zero_mul,one_mul,←sum_filter]
  congr 1
  ext j
  simp [Net.singles,fiber,and_comm]

omit tune [DecidableEq D] in
theorem double_mass (P F : Finset E) (h : History E) (i : Mask D) (g : Net V E D) :
    across g P h (secondPart g P F) i =
      g.exposure (g.records h P 0).get
        (g.doubles P F (g.records h P 0).get univ) i := by
  simp only [across,secondPart,Net.exposure,ite_mul,zero_mul,one_mul,←sum_filter]
  congr 1
  ext j
  simp [Net.doubles,fiber,and_comm]

omit [DecidableEq D] [Fintype E] in
theorem multi_mass (a : Scene g P F h Y T) (i : Mask D) :
    let Z := (g.records h P 0).get
    across g P h (splitFee a) i =
      gross (g.multiEvents P F Z univ) (g.word Z) (Net.duration Z)
        (g.extraRate P F a.paths Z (finalMask g P F T) (Parcel.rights g P h)) i := by
  intro Z
  unfold across gross
  dsimp only
  rw [eq_div_iff (by norm_num : (4:ℚ)≠0)]
  simp only [splitFee,ite_mul,zero_mul,←sum_filter,sum_mul]
  let K := fiber (g.multiEvents P F Z univ) (g.word Z) i
  have he : ((fiber univ (g.word Z) i).filter fun j =>
      2 ≤ g.width F (Z j).cut ∧ Set.InjOn (g.owner P F) (g.crossingSet F (Z j).cut)) = K := by
    ext j
    simp [K,Net.multiEvents,fiber,Net.cutEdges,Net.width,Net.crossingSet,and_comm,and_assoc]
  rw [he]
  apply sum_congr rfl
  intro j _
  simp only [Net.extraRate,Net.fullRate,Net.word,Net.worldFee,Wide.rate,Wide.factor,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,Z,heads,Net.duration,Net.cutEdges,Net.crossingSet]
  ring_nf

end Board
end Scene
end Season
end Era
end
end R85
