import RP.SF167.AllSteps
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable [Fintype E] {ι : Type} {Z Z₁ Z₂ : Finset ι}
   {r s vₜ : ι → V} {y₀ m : ι → ℚ} {D₀ D₁ R δ α β : ℚ} {i₀ j₀ : ι}

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}

variable {q : Rack V E} {z₀ : Patch V E} {L₁ L₂ : Finset ℚ}
   {rise : ℚ → ℚ} {r₀ : ℕ}

variable {ids : Finset ι} {J₁ J₂ : Finset ι} {f : ι → Pouch D}
    {bands black : Finset ℚ} {C₀ T₀ : ℚ} {A₁ : Finset D} {ν : ι → E → ℚ}


abbrev Arm := Width × Bool
def headArm : Arm := (center,false)
def tips (Z : Finset ι) := Z ×ˢ (univ : Finset Arm)
def endsAt (f : ι → Pouch D) (j : ι × Arm) :=
  if j.2.2 then (g.ask (f j.1 j.2.1)).2 else (g.ask (f j.1 j.2.1)).1
def twice (y : ι → ℚ) (j : ι × Arm) := y j.1

omit [DecidableEq ι] in
@[simp] theorem tip_iff {z : ι × Arm} : z ∈ tips Z ↔ z.1 ∈ Z := by simp [tips]

@[simp] theorem tips_union (Z Z' : Finset ι) : tips (Z ∪ Z')=tips Z ∪ tips Z' := by ext; simp

omit [DecidableEq ι] in
theorem tips_sub (h : Z₁ ⊆ Z₂) : tips Z₁ ⊆ tips Z₂ := fun _ hi => tip_iff.mpr (h (tip_iff.mp hi))

omit [DecidableEq ι] in
theorem tips_sep (h : Disjoint Z₁ Z₂) : Disjoint (tips Z₁) (tips Z₂) :=
  disjoint_left.mpr fun _ hi hj => disjoint_left.mp h (tip_iff.mp hi) (tip_iff.mp hj)

omit [DecidableEq ι] in
theorem tips_total (Z : Finset ι) (y : ι → ℚ) : (∑ j ∈ tips Z,twice y j)=
    2*packSize*∑ i ∈ Z,y i := by
  have hl : Fintype.card Arm=Sweep.width*2 := by rw [Fintype.card_prod,width_size,Fintype.card_bool]
  rw [tips,sum_product,mul_sum]
  apply sum_congr rfl
  intro i _
  change (∑ _ : Arm,y i) = _
  rw [sum_const,card_univ,hl,nsmul_eq_mul]
  unfold packSize
  push_cast
  ring

omit [DecidableEq ι] in
theorem tips_bin (Z : Finset ι) (b₀ : ι → ℚ) (t : ℚ) :
    binAt (twice b₀) (tips Z) t = tips (binAt b₀ Z t) := by
  ext; simp only [tip_iff,bin_iff,twice]

omit [DecidableEq ι] in
theorem SideScale.tips (s : SideScale Z y b₀ levels γ) :
    SideScale (Net.tips Z) (twice y) (twice b₀) levels γ :=
  ⟨s.gap,s.active,s.double,fun _ hi => s.place _ (tip_iff.mp hi),
    fun _ hi => s.positive _ (tip_iff.mp hi),fun _ hi => s.covers _ (tip_iff.mp hi),
    fun _ hi => s.rate _ (tip_iff.mp hi)⟩

def entered (g : Net V E D) (f : ι → Pouch D) (i : ι) (U : Finset V) (t : ℚ) :=
  ∃ z : Arm,g.nearby U (g.endsAt f (i,z)) t

def here (g : Net V E D) (f : ι → Pouch D) (Z : Finset ι) (b₀ : ι → ℚ)
    (t : ℚ) (U : Finset V) (c : ℚ) :=
  Z.filter fun i => b₀ i ≤ t ∧ g.entered f i U c

def visibleSide (g : Net V E D) (U : Finset V) (c : ℚ) (e : E) :=
  ∃ x,g.edgeEnd e x ∧ g.nearby U x c

def sightBill (g : Net V E D) (F : Finset E) (U : Finset V) (c d : ℚ) :=
  ∑ e ∈ F.filter (g.visibleSide U c),min (g.cost e) d

def labelsHere (g : Net V E D) (f : ι → Pouch D) (Z : Finset ι) (y b₀ : ι → ℚ)
    (t : ℚ) (U : Finset V) (c : ℚ) :=
  ∑ i ∈ g.here f Z b₀ t U c,y i

def observed (ν : ι → E → ℚ) (F : Finset E) (i : ι) := ∑ e ∈ F,ν i e
def activeOn (ν : ι → E → ℚ) (F : Finset E) (Z : Finset ι) (y : ι → ℚ) :=
  Z.filter fun i => prec*y i ≤ observed ν F i

structure Source [DecidableEq D] (g : Net V E D) (f : ι → Pouch D) (A₁ : Finset D) (Z : Finset ι)
    (y : ι → ℚ) (M₀ T₀ : ℚ) where
  goods : Finset ι → Finset E
  mass : Finset ι → ι → E → ℚ
  positive : ∀ i ∈ Z,0 < y i
  scaled : packSize * ∑ i ∈ Z,y i ≤ T₀
  grows : ∀ {I I' : Finset ι},I ⊆ I' → goods I ⊆ goods I'
  cost : ∀ I ⊆ Z,g.bill (goods I) ≤ T₀
  on : ∀ I ⊆ Z,g.onNames (A₁ ∪ Pouch.collected f I) (goods I)
  direct : ∀ i ∈ Z,∀ v w : Arm,g.within (g.endsAt f (i,v)) (g.endsAt f (i,w)) (M₀*y i)
  nonneg : ∀ I i e,0 ≤ mass I i e
  allowance : ∀ I,∀ i ∈ Z,∀ F,observed (mass I) F i ≤ y i
  contact : ∀ I,∀ i ∈ Z,∀ e,0 < mass I i e → ∀ z : Arm,
    ∃ v, g.edgeEnd e v ∧ g.within (g.endsAt f (i,z)) v (M₀*y i)
  returns : ∀ I ⊆ Z,∀ i ∈ Z,∀ e,0 < mass I i e → ∀ z : Arm,
    g.connectedTo (goods (insert i I)) (g.important (A₁ ∪ Pouch.collected f I)) (g.endsAt f (i,z))
  cap : ∀ J,∀ I ⊆ Z,∀ e,∀ c,0 ≤ c → (∀ i ∈ I,y i ≤ c) →
     (∑ i ∈ I,mass J i e) ≤ min (g.cost e) (M₀*c)

omit [Fintype V] [Fintype E] in
theorem Source.sum [DecidableEq D] {g : Net V E D} (a : Source g f A₁ Z y M₀ T₀) : ∑ i ∈ Z,y i ≤ T₀ :=
  (le_mul_of_one_le_left (sum_nonneg fun _ h => (a.positive _ h).le) pack_one).trans a.scaled
end
end R67.Net
