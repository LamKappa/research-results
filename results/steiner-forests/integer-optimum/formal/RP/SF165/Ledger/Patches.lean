import RP.SF165.Ledger.Sole
import RP.SF165.Ledger.TwoPorts

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ w : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}

open R67.Era.Season.Scene.Brief (realUse one_floor singleTime nonSingle more two_parts young
  exclusive waiting withinOwners switchable stranded mixed position_exclusive width_positive)
open Supply.Pins (span span_time span_one fullDues wallet later live)
variable {key : Mask D → D} {z : Mask D → Rate.Action} {Q : Partition V}
    {N : Registers a} {f n : Occ V E → ℚ} {R : Finset D}

variable {g₀ : Finset V → Occ V E → ℚ}


variable {S : Finset V} {m : V → ℚ} {Z : Finset (TrialID V E)}
def patch (g : Net V E D) (P F : Finset E) (f : Occ V E → ℚ)
    (g₀ : Finset V → Occ V E → ℚ) (o : Occ V E) :=
  if mixed g P F (letter g o) then f o else g₀ (direct g P F o.1 o.2) o

omit tune [DecidableEq D] in
theorem split_mixed (hm : mixed g P F (letter g o)) :
    patch g P F f g₀ o=f o := ite_eq_left hm

omit tune [DecidableEq D] in
theorem split_pure (c : Public.Scene g P F h S m ρ Y T Z)
    (hb : o ∈ book g T) (ho : owners g P F (letter g o)={J}) :
    patch g P F f g₀ o=g₀ J o := by
  have hd := speaker c (at_book.mp hb).1 (at_book.mp hb).2
  change direct g P F o.1 o.2 ∈ owners g P F (letter g o) at hd
  rw [ho,mem_singleton] at hd
  rw [patch,ite_eq_right (Brief.no_mix ho),hd]

omit tune [DecidableEq D] in
theorem occupant (hu : U ∈ g.active r.old)
    (hn : ¬mixed g P F (word g U)) :
    ∃ J,owners g P F (word g U)={J} := by
  obtain ⟨J,hJ⟩ := owner_nonempty (P:=P) (F:=F) hu
  exact ⟨J,position_exclusive hJ hn⟩

omit tune [DecidableEq D] in
theorem only_debit (c : Public.Scene g P F h S m ρ Y T Z)
    (hb : o ∈ book g T) (ho : owners g P F (letter g o)={J}) (v : Finset V → ℚ) :
    netDue g P F v (patch g P F f g₀) o = g₀ J o-closePair g P F o.1 v J := by
  rw [netDue,split_pure c hb ho,nearDue,ho,sum_singleton]

omit [DecidableEq D] in
theorem timely_only (a : Season.Scene g P F h Y T)
    (hr : r ∈ T) (hu : U ∈ g.active r.old) (ho : owners g P F (word g U)={J})
    (hc : Era.count g P F r J≤a.cap J) : a.known (word g U) := by
  intro K hk
  have he := mem_singleton.mp (ho ▸ hk)
  exact ⟨r,hr,U,hu,rfl,he.symm ▸ hc⟩

omit [DecidableEq D] in
theorem solo_tax (hb : Sole a R L s₀ τ z J f) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J}) :
    tax a p ⟨r,U⟩ J ≤ f ⟨r,U⟩-closePair g P F r (adj a z) J := by
  have hx := hb.positive _ hr U hu ho
  by_cases hj : Rebate.Hold g P F h T J
  · rw [tax,ite_eq_left hj,closePair]
    by_cases h₂ : Era.count g P F r J=2
    · have hp := hb.low _ hr _ hu ho hj h₂
      rw [ite_eq_left h₂]
      split <;> linarith only [hp,show Cfg.doc ≤ Cfg.a by decide +kernel,
        show 0≤Cfg.a by decide +kernel]
    simp only [h₂,false_and,ite_false,sub_zero]
    exact hx
  rw [tax,ite_eq_right hj,closePair,(adjust_off hj).1,ite_self,sub_zero]
  split
  next ht =>
    exact (by decide +kernel : Cfg.due ≤ Rate.pureBase).trans
      (hb.pure r hr U hu ho hj (timely_only a hr hu ho ht.1))
  exact hx

end
end R65.Ledger
