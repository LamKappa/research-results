import RP.SF167.Density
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

variable {g} [DecidableEq D] {x₀ : Net.Source g f A₁ ids y M₀ T₀}

variable {N₀ : ℕ}
namespace Source
variable (a₀ : Source g f A₁ ids y M₀ T₀)


include a₀ in
omit [Fintype V] [Fintype E] in
theorem sum_le (hs : Z ⊆ ids) : ∑ i ∈ Z,y i ≤ T₀ := by
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ hi _ => (a₀.positive _ hi).le)).trans a₀.sum

include a₀ in
omit [Fintype V] [Fintype E] in
theorem T_pos : 0 ≤ T₀ := (sum_nonneg fun _ h => (a₀.positive _ h).le).trans a₀.sum

include a₀ in
omit [Fintype V] [Fintype E] in
theorem sum_arms (hs : Z ⊆ ids) : packSize * ∑ i ∈ Z,y i ≤ T₀ :=
  (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun _ hi _ => (a₀.positive _ hi).le))
    pack_pos.le).trans a₀.scaled

def stops (J₁ Z Z₁ : Finset ι) (H : Finset E) :=
  (∑ i ∈ a₀.active (J₁ ∪ Z₁) H (Z \ Z₁),y i) ≤ prec*T₀

structure Limits (M₀ D₀ γ : ℚ) (N₀ : ℕ) : Prop where
  M : 0 ≤ M₀
  boost : 1 ≤ D₀
  age : 1 ≤ (N₀:ℚ)*prec
  room : 2+8*(N₀:ℚ) ≤ D₀*prec
  gap : 0 < γ
  first : D₀*(factor D₀*M₀)*γ ≤ 1
  extra : factor D₀*M₀*((N₀:ℚ)+1)*(2*γ) ≤ prec

structure Record (J₁ : Finset ι) (root : Finset E) (X₀ : Finset V) (levels : Finset ℚ)
    (b₀ : ι → ℚ) (D₀ R : ℚ) (r₀ : ℕ) (q : Rack V E) (Z₁ : Finset ι) : Prop where
  held : a₀.based (J₁ ∪ Z₁) X₀
  form : g.Woven root X₀ levels q (tips Z₁) (g.endsAt f) (twice y) (twice b₀) D₀ R
    (factor D₀*M₀) prec r₀
  density : g.Density root levels q Z₁ f y b₀ M₀ (factor D₀*M₀) r₀
  paid : g.spill root levels q (a₀.goods (J₁ ∪ Z₁)) D₀ ≤
     (2+8*(r₀:ℚ))*T₀ + D₀*prec*(2*packSize*∑ i ∈ Z₁,y i)
  clock : (r₀:ℚ)*prec*T₀ ≤ ∑ i ∈ Z₁,y i

include a₀ in
theorem first_wave (hb : a₀.based J₁ X₀) (h : g.Guard root X₀ D₀ R)
    (ht : D₀*g.bill (root \ a₀.goods J₁) ≤ 2*T₀)
    (levels : Finset ℚ) (b₀ : ι → ℚ) :
    a₀.Record J₁ root X₀ levels b₀ D₀ R 0 (emptyRack V E) ∅ := by
  refine ⟨by simpa only [union_empty] using hb,?_,g.density_empty _ _ _ _ _ _ _ _,?_,by simp⟩
  · rw [show tips (∅ : Finset ι)=∅ by simp [tips]]
    exact g.fabric_blank h _ _ _ _ _ _
  simp only [union_empty,spill,raw_blank,Nat.cast_zero,mul_zero,add_zero,sum_empty]
  have h0 : g.hooksBill levels (emptyRack V E)=0 := by
    simp [hooksBill,emptyRack,Patch.blank,fare]
  rw [h0,add_zero]
  exact ht

variable {a₀}
theorem Record.last (h : a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁)
    (hl : Limits M₀ D₀ γ N₀) (hs : Z₁ ⊆ ids) (hr : r₀ ≤ N₀) :
    g.bill (raw root levels q \ a₀.goods (J₁ ∪ Z₁)) +g.hooksBill levels q ≤ 3*prec*T₀ := by
  have hd := zero_lt_one.trans_le hl.boost
  have hle : (2+8*(r₀:ℚ)) ≤ D₀*prec := le_trans (by gcongr) hl.room
  have hprec : 0 < prec := prec_pos
  refine le_of_mul_le_mul_left (h.paid.trans ?_) hd
  linarith only [mul_le_mul_of_nonneg_right hle a₀.T_pos,
    mul_le_mul_of_nonneg_left (a₀.sum_arms hs) (mul_pos hd hprec).le]

end Source

end
end R67.Net
