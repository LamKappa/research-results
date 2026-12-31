import RP.SF165.Rate.Rows
import RP.SF165.Rate.ActionCosts

namespace R65.Rate
open Cfg

theorem every_col (c : Col) : c ∈ columns := by cases c <;> decide

theorem authorized_branch {g : Signal} {b : Branch} (h : g.send = true ∨ b.mode = 0) :
    b ∈ branches g := by
  rcases b with ⟨u,q,v⟩
  unfold branches
  split
  · cases u <;> cases v <;> rcases three_cases q with rfl|rfl|rfl <;> decide
  next hneg =>
    have he : q = 0 := h.resolve_left hneg
    subst q
    cases u <;> cases v <;> decide

theorem Span.flex_eq (y : Span) (k : Kind) (s f : ℚ) (z : Action) (b : Branch) :
    let l := z.time b
    y.dot (earlyFlex z.toSignal (contract k s f) z.toBody b) =
      y.origin s z - z.D*y.total +
      (z.allow-l.alt)*y.dot (flexibleOffer s b.mode) + l.alt*(s-R*f)*y.total +
      l.st*y.dot (earlyG s f b.second) + l.on*y.dot (earlyA f) + l.lift*y.dot (earlyU f) := by
  let l := z.time b
  have he : earlyFlex z.toSignal (contract k s f) z.toBody b =
      fun c => earlyBase z.toSignal (contract k s f) z.toBody c +
        (z.allow-l.alt)*flexibleOffer s b.mode c + l.alt*(s-R*f) +
        l.st*earlyG s f b.second c + l.on*earlyA f c + l.lift*earlyU f c := rfl
  rw [he]
  simp only [dot_add,dot_mul,dot_base,dot_const,l]
  ring

namespace Paid
variable {k : Kind} {s f : ℚ} {miss : Bool} {z : Action}
variable (hz : Paid k s f miss z)
include hz

theorem ordinary_early (hn : flexible k miss = false) (c : Col) :
    -σ ≤ earlyBase z.toSignal (contract k s f) z.toBody c +
      z.allow*ordinaryOffer (contract k s f) c := by
  have h : Bill.ordinary c ∈ billsEarly k miss z.toSignal := by
    rw [billsEarly,hn]
    exact List.mem_map.mpr ⟨c,every_col c,rfl⟩
  exact hz.money (.ordinary c) (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h))))

theorem flexible_early (hf : flexible k miss = true) (b : Branch)
    (h : z.send = true ∨ b.mode = 0) :
    within z.toSignal b (z.time b) ∧
    ∀ c, -σ ≤ earlyFlex z.toSignal (contract k s f) z.toBody b c := by
  have hb := authorized_branch h
  refine ⟨hz.timing hf b hb,?_⟩
  intro c
  have h₁ : Bill.early b c ∈ billsEarly k miss z.toSignal := by
    rw [billsEarly,ite_eq_left hf]
    exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,every_col c,rfl⟩⟩
  exact hz.money (.early b c) (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h₁))))

theorem ordinary_row (hn : flexible k miss = false) (y : Span) :
    z.D*y.total ≤ y.origin s z + z.allow*y.standard s + σ*y.total := by
  have ht := y.dot_lower _ (hz.ordinary_early hn)
  rw [Span.dot_add,Span.dot_base,Span.dot_mul,Span.dot_standard] at ht
  linarith only [ht]

theorem flexible_row (hf : flexible k miss = true) (y : Span) :
    z.D*y.total ≤ y.origin s z + z.allow*y.bothWays s f + y.dualTime s f + σ*y.total := by
  obtain ⟨mode,hmode,hs⟩ := y.supported s f z.allow z.send hz.authorize.1 hz.silent
  obtain ⟨b,hb,ht⟩ := y.timing s f z.toSignal mode
  subst mode
  obtain ⟨hL,hc⟩ := hz.flexible_early hf b hmode
  have h₁ := ht _ hL
  have h₂ := hs _ hL.1 hL.2.1
  have h₃ := y.dot_lower _ hc
  rw [Span.flex_eq] at h₃
  linarith only [h₁,h₂,h₃]

end Paid
end R65.Rate
