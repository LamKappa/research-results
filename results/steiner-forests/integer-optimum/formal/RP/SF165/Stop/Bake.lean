import RP.SF165.Stop.Register
import RP.SF165.Stop.Many

/-! Complete the fractional cover exactly. Every award is an integer
multiple of one common unit. The total error here is at most 6.5h. -/

namespace R65.Stop.Units
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [DecidableEq V] {s b : Finset V} {l : List W} {w : W}
    {a : W → Finset V} {p : V → ℚ} {v : V} {d : V → ℕ} {c : ℚ}

namespace Auction
variable {A : Auction V W} {Valid : W → Prop} {r : Register V W}

omit [DecidableEq V] in
theorem score_sum (A : Auction V W) (l : List W) :
    total A.score l = (1+Cfg.h/2) * total (fun w => mass A.price (A.area w)) l -
      total A.cost l := by
  induction l with
  | nil => simp [total]
  | cons w l ih => rw [charge_cons,ih,charge_cons,charge_cons,score]; ring

variable [QCode V]

def spare (A : Auction V W) (l : List W) :=
  many A.keys (fun v => copies - count A.area l v) A.solo

def bake (A : Auction V W) :=
  let l := (A.run A.limit).2.1
  l ++ A.spare l

theorem Rules.supply (h : A.Rules Valid c) (hv : v ∈ A.keys) :
    count A.area A.bake v = copies := by
  have hs := (h.records A.limit).supply hv
  rw [(h.records A.limit).finish] at hs
  unfold bake
  dsimp only
  rw [append,spare,many_count (a:=A.area) (s:=A.keys) (f:=A.solo)
    (fun _ he => (h.single _ he).2.1) _ hv]
  omega

theorem Rules.good (h : A.Rules Valid c) (hw : w ∈ A.bake) :
    Valid w ∧ (A.area w).Nonempty ∧ A.area w ⊆ A.keys := by
  rcases List.mem_append.mp hw with hu|hu
  · exact (h.records A.limit).kept _ hu
  obtain ⟨i,hi,rfl⟩ := many_of_mem hu
  obtain ⟨hh,he,_⟩ := h.single i hi
  rw [he]
  exact ⟨hh,singleton_nonempty _,singleton_subset_iff.mpr hi⟩

theorem Rules.total_mass (h : A.Rules Valid c) :
    total (fun w => mass A.price (A.area w)) A.bake =
      copies * mass A.price A.keys := by
  rw [charged (fun _ hw => (h.good hw).2.2),mass,mul_sum]
  exact sum_congr rfl fun _ hv => by rw [h.supply hv]

theorem Rules.spare_gain (h : A.Rules Valid c) (l : List W) :
    0 ≤ total A.score (A.spare l) := by
  apply charge_nn
  intro w hw
  obtain ⟨i,hi,rfl⟩ := many_of_mem hw
  obtain ⟨_,he,hc⟩ := h.single i hi
  rw [score,hc,he,mass,sum_singleton]
  linarith only [mul_pos Cfg.h_pos (h.pos i hi)]

theorem Rules.bill (h : A.Rules Valid c) :
    total A.cost A.bake ≤ copies * (c + 13*Cfg.h/2*mass A.price A.keys) := by
  have ha := h.records A.limit
  have hl := (safe (s:=A.keys) (p:=A.price) (fun _ hv => (h.pos _ hv).le) _).trans ha.funds
  rw [ha.finish,missCharge] at hl
  have hu : total A.score (A.run A.limit).2.1 ≤ total A.score A.bake := by
    unfold bake
    dsimp only
    rw [charge_append]
    exact le_add_of_nonneg_right (h.spare_gain _)
  rw [score_sum A A.bake,h.total_mass] at hu
  linarith only [hl,hu]

end Auction

end
end R65.Stop.Units
