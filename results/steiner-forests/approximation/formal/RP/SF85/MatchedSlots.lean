import RP.SF85.IncomePort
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

namespace Board
variable (v : Board a cfg s₀ τ) (w : Family a)


def actualShare (Q : Partition V) (c : Policy g P F T) (_ : Era V E) (U : Finset V) :=
  Rates.θ*a.chance c a.baseGroups (word g U)+(1-Rates.θ)*a.chance v.full Q (word g U)

theorem exact_slots (Q : Partition V) (c : Policy g P F T) :
    sumOver g T (fun r U => v.actualShare Q c r U*s₀ (word g U)) =
      Rates.θ*yieldAt a c a.baseGroups s₀ + (1-Rates.θ)*yieldAt a v.full Q s₀ := by
  simp only [actualShare,add_mul,mul_assoc,total_add,total_mul]
  rfl

theorem realize {Q : Partition V} (hq : v.Best Q) (hr : room cfg) (c : Policy g P F T) :
    v.Captures c (v.actualShare Q c) :=
  ⟨_,_,a.base_fits v.cap hr,hq.1,(v.exact_slots _ _).le⟩

theorem slot_total (c : Policy g P F T) :
    sumOver g T (fun r U => v.slots w c r U*s₀ (word g U)) =
      Rates.θ*yieldAt a c a.baseGroups s₀+(b₀-Rates.θ)*yieldAt a v.full a.baseGroups s₀+
      ((b₂/2)*tally g P h s₀ (a.req fun J K => w.left J=K)+
       (b₂/2)*tally g P h s₀ (a.req fun J K => w.right J=K)+
       b₃*tally g P h s₀ (a.req (extra g P F h T))+
       b₄*tally g P h s₀ (a.pairAvg w.w)) := by
  simp only [slots,yieldAt,tallied a.clock]
  unfold tally
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold entitled baseShare Family.bonus Family.firstHalf
  ring

theorem enough_slots [Nonempty V] {Q : Partition V} (hq : v.Best Q) (hr : room cfg)
    (c : Policy g P F T) :
    sumOver g T (fun r U => v.slots w c r U*s₀ (word g U)) ≤
      sumOver g T (fun r U => v.actualShare Q c r U*s₀ (word g U))+5*ε*g.bill F := by
  rw [v.exact_slots,v.slot_total]
  have h₁ := hq.2 _ (a.base_fits v.cap hr)
  have h₂ := v.allot hq hr (leader univ w.left)
  have h₃ := v.allot hq hr (leader univ w.right)
  have h₄ := v.allot hq hr (extra_thin a.clock a.history)
  have h₅ := v.avg_tally hq hr w.w
  have hm := mul_nonneg eps_pos.le (g.bill_nn F)
  norm_num [Rates.θ,Rates.ω,b₀,b₂,b₃,b₄]
  linarith only [h₁,h₂,h₃,h₄,h₅,hm]

theorem earned [Nonempty V] (hr : room cfg) (c : Policy g P F T)
    (hcore : k*Y ≤ sumOver g T (v.revenue c (v.slots w c)) +
      (4995*ε*g.bill F+10*a.lost v.menu)) : Posts v := by
  obtain ⟨Q,hQ⟩ := v.best_exists hr
  refine ⟨c,_,v.realize hQ hr c,?_⟩
  have he := v.enough_slots w hQ hr c
  unfold revenue at hcore ⊢
  rw [total_add] at hcore ⊢
  linarith only [hcore,he]

end Board
end Scene
end Season
end Era
end
end R85
