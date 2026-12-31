import RP.SF167.LastDebit
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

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


def netDebit (u : ι → ℚ) (T₀ : ℚ) (root : Finset E) (levels : Finset ℚ)
    (q : Rack V E) (Z₁ : Finset ι) (g : Net V E D) :=
  p*(g.bill (raw root levels q)+g.hooksBill levels q)-(∑ i ∈ Z₁,u i) + 42*prec*T₀

def Earns (u : ι → ℚ) (v : Finset ι → ℚ) :=
  ∀ I ⊆ ids,∀ H,
    p*g.bill (a₀.goods I ∩ H) - (∑ i ∈ I,u i) + 49*prec*T₀ -
        (∑ i ∈ ids \ I,observed (a₀.mass I) H i) ≤ v I

variable {a₀} {u₀ : ι → ℚ} {v : Finset ι → ℚ}

theorem Record.score (h : a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁)
    (hl : Limits M₀ D₀ γ N₀) (hr : r₀ ≤ N₀)
    (hs : Z₁ ⊆ Z) (hz : Z ⊆ ids) (hj : J₁ ⊆ ids) (hd : Disjoint J₁ Z)
    (hall : a₀.stops J₁ Z Z₁ (raw root levels q))
    (hfree : ∑ i ∈ ids \ (J₁ ∪ Z),y i ≤ 2*prec*T₀) (he : a₀.Earns u₀ v) :
    netDebit u₀ T₀ root levels q Z₁ g ≤ v (J₁ ∪ Z₁) + ∑ i ∈ J₁,u₀ i := by
  have hx := h.last hl (hs.trans hz) hr
  have hh := a₀.unbought hz hall hfree
  let H := raw root levels q
  let G := a₀.goods (J₁ ∪ Z₁)
  have ha := he _ (union_subset hj (hs.trans hz)) H
  have h1 : g.bill (H \ G)+g.bill (G ∩ H)=g.bill H := by
    rw [inter_comm,←g.disjoint_bill (disjoint_sdiff_inter H G),sdiff_union_inter]
  rw [sum_union (hd.mono_right hs)] at ha
  change g.bill (H \ G) + g.hooksBill levels q ≤ _ at hx
  change p*g.bill (G ∩ H)-_+_-_ ≤ _ at ha
  unfold netDebit
  change p*(g.bill H+g.hooksBill levels q)-_+_ ≤ _
  have hp : p ≤ 1 := by norm_num [p]
  have hn : 0 ≤ 3*prec*T₀ := mul_nonneg (mul_nonneg (by norm_num) prec_pos.le) a₀.T_pos
  linarith only [ha,hh,(mul_le_mul_of_nonneg_left hx p_pos.le).trans (mul_le_of_le_one_left hn hp),
    congrArg (fun t => p*t) h1]

structure Drawing (g : Net V E D) (f : ι → Pouch D) (y b₀ : ι → ℚ)
    (Z₁ : Finset ι) (A : Finset D) (levels : Finset ℚ)
    (M₀ D₀ R : ℚ) (N₀ : ℕ) (root : Finset E) (q : Rack V E) : Prop where
  request : g.onNames A root
  built : ∃ n ≤ N₀, g.Woven root (g.important A) levels q (tips Z₁)
    (g.endsAt f) (twice y) (twice b₀) D₀ R (factor D₀*M₀) prec n ∧
     g.Density root levels q Z₁ f y b₀ M₀ (factor D₀*M₀) n

theorem real_offer [Nonempty V] (a₀ : Source g f A₁ ids y M₀ T₀)
    (hl : Limits M₀ D₀ γ N₀)
    (hs : SideScale Z y b₀ levels γ) (hz : Z ⊆ ids) (hj : J₁ ⊆ ids) (hd : Disjoint J₁ Z)
    (hR : 0 < R) (hbudget : (2*D₀*R)*(g.important (A₁ ∪ Pouch.collected f J₁)).card ≤ T₀)
    (hfree : ∑ i ∈ ids \ (J₁ ∪ Z),y i ≤ 2*prec*T₀) (he : a₀.Earns u₀ v) :
    ∃ Z₁ ⊆ Z,∃ root q, Drawing g f y b₀ Z₁ (A₁ ∪ Pouch.collected f J₁) levels M₀ D₀ R N₀ root q ∧
       netDebit u₀ T₀ root levels q Z₁ g ≤ v (J₁ ∪ Z₁) + ∑ i ∈ J₁,u₀ i := by
  obtain ⟨root,h₀,h₁,_⟩ := g.raw_core (a₀.on _ hj) hl.boost hR
  have h2 : D₀*R<2*D₀*R := by linarith only [mul_pos (zero_lt_one.trans_le hl.boost) hR]
  have hb : D₀*g.bill (root \ a₀.goods J₁) ≤ 2*T₀ :=
    h₁.trans (by linarith only [hbudget,a₀.cost _ hj])
  obtain ⟨i,hi,q,L,hs',h,hstop⟩ := a₀.launch hl hs hz hj (a₀.initial J₁) (h₀.shield h2) hb
  exact ⟨L,hs',_,_,⟨h₀.on,i,hi,h.form,h.density⟩,h.score hl hi hs' hz hj hd hstop hfree he⟩

end Source

end
end R67.Net
