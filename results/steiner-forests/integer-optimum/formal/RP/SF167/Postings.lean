import RP.SF167.MarkedRate
import RP.SF167.Relaxation
namespace R67
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {i j : Mask D} {d : D} {t : ℕ}

namespace Market
variable {M : Market E D} [DecidableEq D]
def Posted (M : Market E D) (g : Net V E D) (P : Finset E) (h : History E) (t : ℕ) :=
  ∀ i,Bid.Auth g P (Badge.wanted g P h t) (M.bid i)

theorem Posted.receipt (h₀ : M.Posted g P h t)
    {x : Bid E D} (hq : M.Requested g (g.publicTime P h) x) :
    Bid.Auth g P (Badge.wanted g P h t) x := by
  rcases hq with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact h₀ i
  exact Bid.auth_batch _ _ (fun i _ => h₀ i) (fun _ _ hi => Badge.wanted_sub hi)

variable [Fintype E]
omit [Fintype E] in
theorem Posted.usable (h₀ : M.Posted g P h t) (hh : g.Progress P g.cost h)
    (hp : (g.labels P h).Nonempty) (hf : g.Minimal P F) {s : E → Mask D} (hs : g.Routing P F s)
    (l : Finset V → Mask D)
    (hl : ∃ L, L ≤ g.volume h P ∧
      g.bill M.stop ≤ 2*u*g.volume h P + haltWeight*g.bill F + k*L + quoteSlack*k*g.volume h P ∧
      k*L + p*M.C g - J*M.earned (g.travel P F h t s l) ≤
        2*u*(g.bill F-g.volume h P) + compErr*g.bill F) :
    Nonempty (M.Ready g P h F) := by
  obtain ⟨w,h1⟩ := Net.current (n:=t) hh hp hf hs l
  exact ⟨⟨_,⟨(fun j => ⟨(w j).1,(w j).2.trans (le_mul_of_one_le_left
    (g.public_nn P h j) (by norm_num [refundCap]))⟩),hl⟩,fun _ _ hq => h1 _ (h₀.receipt hq).cert⟩⟩

end Market
end
end R67
