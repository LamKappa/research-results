import RP.SF85.TripleChance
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
open Rates (b₀ b₂ b₃ b₄)
variable {c : Policy g P F T}


structure Family (a : Scene g P F h Y T) where
  w : Pack g P F T
  left : Finset V → Finset V
  right : Finset V → Finset V
  covers : ∀ J J',candidate g P F T h J J' → left J=J' ∨ right J=J'

omit [DecidableEq D] [Fintype E] in
theorem family [Nonempty V] (a : Scene g P F h Y T) : Nonempty (Family a) := by
  obtain ⟨w⟩ := coordinated a.clock
  obtain ⟨f,b,hb⟩ := first_two a.clock a.history
  exact ⟨⟨w,f,b,hb⟩⟩

namespace Family
variable (m₀ : Family a)
def firstHalf (i : Mask D) :=
  (a.req (fun J K => m₀.left J=K) i+a.req (fun J K => m₀.right J=K) i)/2

def bonus (i : Mask D) :=
  b₂*m₀.firstHalf i + b₃*a.req (extra g P F h T) i + b₄*a.pairAvg m₀.w i

omit [DecidableEq D] [Fintype E] in
theorem half_nn (i : Mask D) : 0 ≤ m₀.firstHalf i :=
  div_nonneg (add_nonneg (a.req_ok _ i).1 (a.req_ok _ i).1) (by norm_num)

omit [DecidableEq D] [Fintype E] in
theorem half (hk : a.known i) (ho : owners g P F i={J,J'}) (he : candidate g P F T h J J') :
    1/2 ≤ m₀.firstHalf i := by
  unfold firstHalf
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rcases m₀.covers _ _ he with h|h
  · rw [req_pair hk (H:=fun j k => m₀.left j=k) ho h]
    exact le_add_of_nonneg_right (a.req_ok _ _).1
  rw [req_pair hk (H:=fun j k => m₀.right j=k) ho h]
  exact le_add_of_nonneg_left (a.req_ok _ _).1

omit [DecidableEq D] [Fintype E] in
theorem bonus_nn (i : Mask D) : 0≤m₀.bonus i :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num [b₂]) (m₀.half_nn _))
    (mul_nonneg (by norm_num [b₃]) (a.req_ok _ _).1))
    (mul_nonneg (by norm_num [b₄]) (a.pair_nn _ _))

omit [DecidableEq D] [Fintype E] in
theorem bonus_all (hb : a.basic i) : m₀.bonus i = 1-b₀ := by
  unfold bonus firstHalf
  simp only [req_full hb,pair_whole hb]
  norm_num [b₀,b₂,b₃,b₄]

end Family

namespace Board
variable (v : Board a cfg s₀ τ) (w : Family a)

def baseShare (c : Policy g P F T) (i : Mask D) :=
  Rates.θ * a.chance c a.baseGroups i+(b₀-Rates.θ)*a.chance v.full a.baseGroups i
def entitled (c : Policy g P F T) (i : Mask D) := v.baseShare c i+w.bonus i
def slots (c : Policy g P F T) (_ : Era V E) (U : Finset V) :=
  v.entitled w c (word g U)

theorem base_nn (c : Policy g P F T) (i : Mask D) : 0 ≤ v.baseShare c i :=
  add_nonneg (mul_nonneg Rates.ωpos.le (a.chance_range _ _ _).1)
    (mul_nonneg (by norm_num [b₀,Rates.θ,Rates.ω]) (a.chance_range _ _ _).1)
theorem given_nn (c : Policy g P F T) (i : Mask D) : 0 ≤ v.entitled w c i :=
  add_nonneg (v.base_nn _ _) (w.bonus_nn i)

theorem in_base (hk : a.known i) (hb : together g P F a.baseGroups i)
    (c : Policy g P F T) : v.baseShare c i =
      if respects (h:=h) c i then b₀ else b₀-Rates.θ := by
  have hf : a.chance v.full a.baseGroups i=1 := ite_eq_left ⟨hk,v.trained _,hb⟩
  rw [baseShare,hf,mul_one,chance]
  by_cases he : respects (h:=h) c i <;> simp [hk,hb,he]

theorem normal_share (hr : r ∈ T) (hu : U ∈ g.active r.old) (hn : a.normal r U)
    (c : Policy g P F T) : v.baseShare c (word g U) =
      if respects (h:=h) c (word g U) then b₀ else b₀-Rates.θ :=
  v.in_base (a.ordinary_group hr hu hn).1 (a.ordinary_group hr hu hn).2 _

theorem basic_share (hb : a.basic i) (c : Policy g P F T) :
    v.entitled w c i = if respects (h:=h) c i then 1 else 1-Rates.θ := by
  obtain ⟨J,hj⟩ := card_eq_one.mp hb.2
  rw [entitled,v.in_base hb.1 (same_pure a.group_base hj),w.bonus_all hb]
  split <;> ring
end Board
end Scene
end Season
end Era
end
end R85
