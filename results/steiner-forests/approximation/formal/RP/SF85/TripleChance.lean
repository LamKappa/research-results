import RP.SF85.Tally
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


open Clusters Tracks
def picked (w : Pack g P F T) (f : Finset V → Bool) : Links V :=
  contact (w.drawn f) (plain g P F T 3)

def pairAvg (a : Scene g P F h Y T) (w : Pack g P F T) (i : Mask D) :=
  Coins.avg fun f => a.req (picked w f) i

def sight (w : Pack g P F T) (r : Era V E) (U J : Finset V) (b : Bool) : ℚ :=
  if strikes g r U (w.samples J b) then 1 else 0
def odds (n : ℕ) : ℚ := if n=2 then 1 else 1/2
omit tune in
theorem odds_pos (n : ℕ) : 0 ≤ odds n := by unfold odds;split <;> norm_num
omit tune [DecidableEq D] [Fintype E] in
theorem observed (w : Pack g P F T)
    (hr : r ∈ T) (hu : U ∈ traffic g P F r J) (hs : count g P F r J ≤ 3)
    (b : Bool) :
    2*odds (count g P F r J) ≤ sight w r U J b+sight w r U J (!b) := by
  by_cases ht : count g P F r J=2
  · have he (b : Bool) : sight w r U J b=1 :=
      ite_eq_left (both_present ((w.sound J).1 b) hr hu ht)
    norm_num [odds,he,ht]
  have h₁ (b : Bool) : 0 ≤ sight w r U J b := by unfold sight;split <;> norm_num
  obtain ⟨p,hp⟩ := (w.sound J).2 _ hr _ hu hs
  have he : sight w r U J p=1 := ite_eq_left hp
  have h₂ : 1≤sight w r U J true+sight w r U J false := by
    cases p <;> linarith only [he,h₁ true,h₁ false]
  cases b <;> norm_num [odds,ht] <;> linarith only [h₂]

omit [DecidableEq D] [Fintype E] in
theorem pair_lower (w : Pack g P F T)
    (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hk : a.known (word g U)) (ho : owners g P F (word g U)={J,J'}) (hn : J≠J')
    (h₁ : count g P F r J ≤ 3) (h₂ : count g P F r J' ≤ 3) :
    odds (count g P F r J)*odds (count g P F r J') ≤ a.pairAvg w (word g U) := by
  have hy : U ∈ traffic g P F r J := mem_filter.mpr ⟨hu,by rw [ho];exact mem_insert_self ..⟩
  have hz : U ∈ traffic g P F r J' := mem_filter.mpr ⟨hu,by
    rw [ho];exact mem_insert_of_mem (mem_singleton_self _)⟩
  unfold pairAvg
  refine Coins.independent _ hn (odds_pos _) (odds_pos _) _ _
    (observed w hr hy h₁) (observed w hr hz h₂) ?_
  intro f
  have h₃ := (a.req_ok (picked w f) (word g U)).1
  unfold sight
  split
  next hy' =>
    split
    next hz' =>
      have h₄ : picked w f J J' := actual (w.drawn f) _ hr hu ho hn
        ⟨card_pos.mpr ⟨U,hy⟩,h₁⟩ ⟨card_pos.mpr ⟨U,hz⟩,h₂⟩ hy' hz'
      rw [req_pair hk ho h₄,one_mul]
    rw [mul_zero];exact h₃
  rw [zero_mul];exact h₃

omit [DecidableEq D] [Fintype E] in
theorem pair_nn (a : Scene g P F h Y T) (w : Pack g P F T) (i : Mask D) :
    0≤a.pairAvg w i := Coins.lower fun _ => (a.req_ok _ i).1

omit [DecidableEq D] [Fintype E] in
theorem pair_whole (hb : a.basic i) (w : Pack g P F T) : a.pairAvg w i=1 := by
  simp only [pairAvg,req_full hb,Coins.flat]

namespace Board
variable (v : Board a cfg s₀ τ)
theorem avg_tally {B : Partition V} (hb : v.Best B) (hr : room cfg) (w : Pack g P F T) :
    tally g P h s₀ (a.pairAvg w) ≤ yieldAt a v.full B s₀ + 5*ε*g.bill F := by
  have h₁ (f : Finset V → Bool) : Thin univ (picked w f) :=
    sparse a.clock (w.ready f) le_rfl _
  have h₂ := Coins.upper fun f => v.allot hb hr (h₁ f)
  rw [tally]
  unfold pairAvg
  simp only [←Coins.right]
  rw [Coins.on_finset]
  exact h₂
end Board
end Scene
end Season
end Era
end
end R85
