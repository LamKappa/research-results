import OBP.State
import OBP.PhaseSeed

/-! Construct the entire initial input. If its ratio is already high,
stop there. Otherwise fill a single early bin containing all first items. -/

namespace OBP
open Multiset

theorem Online.packing (A : Online) {xs : List Item} (hv : Valid xs) :
    Pack (cost A xs) (xs : Bin) := by
  rw [cost, ← A.contents hv]
  have hg := A.good hv
  generalize A.run xs = bs at hg ⊢
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    rw [List.forall_mem_cons] at hg
    rw [List.length_cons, List.sum_cons]
    exact .add hg.1.2 (ih hg.2)

private theorem from_replicate {e : Bin} {q : ℝ} {a : ℕ}
    (he : e.map Item.s = replicate a q) :
    (∀ x ∈ e, x.s = q) ∧ vol e = (a:ℝ)*q := by
  constructor
  · intro x hx
    have hs : x.s ∈ e.map Item.s := mem_map_of_mem Item.s hx
    rw [he] at hs
    exact eq_of_mem_replicate hs
  · rw [vol, he, sum_replicate, nsmul_eq_mul]

/-- Version 2 uses the same initial tiny stock for both size ranges. -/
theorem seed (A : Online) {d : Plan} (h : d.Bounds) (r C : ℝ) (m G M : ℕ)
    (unit : (G:ℝ)*d.u = 1) (hgrid : (3*(M:ℝ))*d.u ≤ 1)
    (hm : m ≤ M) (hM : 2 ≤ (M:ℝ)) (stop : r*M+C < 3*(M:ℝ)) :
    WinAt A d.cap r C m ∨ ∃ w : State A d, (m:ℝ) ≤ vol (w.xs : Bin) ∧
      1 ≤ w.J ∧ (M:ℝ)-d.ρ-(d.γ-d.bonus)*(M-1) ≤ w.Q := by
  have hq := h.pos
  have g : Gap A [] 0 1 :=
    ⟨trivial, le_rfl, zero_lt_one, by simp, by simp [A.nil]⟩
  obtain ⟨L,a,b,hh,hk⟩ := phaseSeed _ g.start g.moves d.u (M*G) hq (h.small.trans h.unit)
  obtain ⟨xs,e,o,t,i,j,gx,_,hti,_,hcost,hpart,he,ho,hte,hto⟩ := g.finish hh
  simp [cost, A.nil] at hcost
  change cost A xs = a at hcost
  simp only [coe_nil, zero_add] at hpart
  obtain ⟨heq,hev⟩ := from_replicate he
  obtain ⟨hoq,hov⟩ := from_replicate ho
  have hvol : vol (xs : Bin) = M := by
    rw [hpart,vol_add,hev,hov,← add_mul,← Nat.cast_add,hk,Nat.cast_mul,mul_assoc,unit,mul_one]
  have hcov : Covers (xs : Bin) t := by
    rw [hpart]
    intro x hx
    rcases mem_add.mp hx with hx | hx
    · exact hte x hx
    exact ⟨(hto x hx).1, hti.trans (gx.lt.le.trans (hto x hx).2)⟩
  have cap : ∀ x ∈ xs, x.s ≤ d.cap := by
    intro x hx
    change x ∈ (xs : Bin) at hx
    rw [hpart] at hx
    exact ((mem_add.mp hx).elim (heq x) (hoq x)).le.trans h.small
  by_cases many : 3*(M:ℝ) ≤ (a:ℝ)
  · left
    have allq : ∀ x ∈ (xs : Bin), x.s = d.u := by
      rw [hpart]
      intro x hx
      exact (mem_add.mp hx).elim (heq x) (hoq x)
    have hopt : opt xs = M := by
      have hl := (opt_pack gx.valid).volume
      rw [hvol] at hl
      exact le_antisymm (opt_le (tiny_pack allq hq ⟨_,unit.symm⟩ hvol hcov))
        (by exact_mod_cast hl)
    refine ⟨xs,gx.valid,cap,hopt.symm ▸ hm,?_⟩
    rw [hopt,hcost]
    exact stop.trans_le many
  right
  have haq : (a:ℝ)*d.u ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_of_not_ge many) hq.le).trans hgrid
  have hak : a ≤ G := by
    exact_mod_cast (le_of_mul_le_mul_right (haq.trans unit.ge) hq)
  have hfill : (↑(G-a) : ℝ)*d.u = 1 - vol e := by
    rw [Nat.cast_sub hak, sub_mul, unit, hev]
  have htotal := hvol
  rw [hpart,vol_add] at htotal
  obtain ⟨fill,s,rfl,hf⟩ := tiny_split hoq hq (k := G-a) (by linarith)
  have hone : vol (e+fill) = 1 := by rw [vol_add,hf,hfill]; ring
  have hfit : Fits (e+fill) := by
    refine ⟨hone.le,t,?_⟩
    intro x hx
    apply hcov x
    rw [hpart, ← add_assoc]
    exact mem_add.mpr (.inl hx)
  let w : State A d :=
    { xs := xs, l := i, u := j, g := gx, bounded := cap
      B := 1, past := e+fill, s := s, m := 0
      partition := by rw [hpart,add_zero,add_assoc]
      early := by simpa using Pack.add hfit Pack.nil
      tiny := fun x hx => hoq x (mem_add.mpr (.inr hx))
      medium := by simp
      spans := by
        rw [add_zero]
        intro x hx
        obtain ⟨h₁,h₂⟩ := hto x (mem_add.mpr (.inr hx))
        exact ⟨h₁.trans hti,h₂⟩ }
  have hstock : vol s = (M:ℝ)-1 := by
    rw [vol_add] at htotal
    linarith
  have hlow := (A.packing gx.valid).volume
  rw [hvol] at hlow
  refine ⟨w,?_,?_,?_⟩
  · change (m:ℝ) ≤ vol (xs : Bin)
    rw [hvol]
    exact_mod_cast hm
  · simp [State.J,w,hstock]
    linarith
  · simp only [State.Q,State.P,State.J,w,vol_add,vol_zero,hstock,card_zero,
      Nat.cast_zero,Nat.cast_one, hcost]
    rw [hcost] at hlow
    linarith

end OBP
