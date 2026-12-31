import RP.SF167.StillDue
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}
variable {I : Finset (Mask D)} {primary : Bool} {run : Finset V → Bool}

theorem entry_early (hi : i ∈ B.chosen R m J) : a.early i J := (mem_filter.mp hi).2.1

omit [Fintype E] [DecidableEq D] in
theorem not_late (hb : b ∈ book g T) (hi : foreign a J (letter g b)) :
    a.cap J < count g P F b.1 J := by
  obtain ⟨ht,hu⟩ := at_book.mp hb
  exact lt_of_not_ge fun hn => hi.2 ⟨_,ht,_,hu,rfl,hn⟩

omit [Fintype E] [DecidableEq D] in
theorem pure_lost (hi : a.early i J) : foreign a J i := by
  refine ⟨hi.1.symm ▸ mem_singleton_self _,?_⟩
  intro hn
  apply hi.2
  refine ⟨?_,by rw [hi.1,card_singleton]⟩
  intro K h
  have he := mem_singleton.mp (hi.1 ▸ h : K ∈ ({J} : Finset (Finset V)))
  exact he.symm ▸ hn

theorem loss_nn (b : Occ V E) (J : Finset V) : 0 ≤ B.lossAt R J b := by
  unfold lossAt; split <;> norm_num

theorem want_pos (hb : b ∈ book g T) (m : Mode) (J : Finset V) :
    0 ≤ B.wantAt R m J b ∧ B.wantAt R m J b ≤ 2 := by
  unfold wantAt
  split
  · have h₀ := B.bounded R (U:=b.2) (listed a.clock hb) J m
    refine ⟨h₀.1,h₀.2.trans ?_⟩
    cases B.band R J b.2 <;> cases m <;> norm_num [Stats.allowance,Stats.vector]
  split <;> norm_num

theorem still_due (hb : b ∈ book g T)
    (hs : I ⊆ B.chosen R (style primary run J) J) :
    p*B.wantAt R (style primary run J) J b ≤
      B.money R primary run J I b+p*B.lossAt R J b := by
  have h₀ := B.cash_parts R hb primary run J I
  have hl := mul_nonneg p_pos.le (B.loss_nn R b J)
  let m := style primary run J
  let M := B.folder R primary run
  by_cases hx : foreign a J (letter g b)
  · by_cases he : M.edgeCase J b.2
    · apply le_trans _ (le_add_of_nonneg_left h₀.1)
      apply mul_le_mul_of_nonneg_left _ p_pos.le
      change ∃ x ∈ g.important (R.names J), x ∈ b.2 at he
      rw [lossAt,ite_eq_left (And.intro (not_late hb hx) he)]
      exact (B.want_pos R hb _ _).2
    apply le_add_of_le_of_nonneg _ hl
    unfold wantAt
    split
    next ha =>
      by_cases hi : letter g b ∈ B.chosen R m J
      · exact B.own_claim R hb he hi
      exact B.when_not R hb hs he ha hi
    split
    next hu =>
      rw [mul_one]
      apply B.single R hb hs he _ hu.2.2.2
      · intro hn
        exact (hu.1 (by simp [style,hn])).elim
      intro hn
      have hy := (B.entry_early R (hs hn)).1
      have hz := hu.2.2.1
      rw [hy,card_singleton] at hz
      exact (lt_irrefl _ hz)
    rw [mul_zero]
    exact h₀.1
  have h₁ : ¬a.early (letter g b) J := fun h => hx (pure_lost h)
  have h₂ : ¬stranded a J b := fun h => hx h.1
  simp only [wantAt,ite_eq_right h₁,h₂,and_false,ite_false,mul_zero]
  exact add_nonneg h₀.1 hl

def earnings (m : Mode) (J : Finset V) := total (book g T) (B.wantAt R m J)
def expenses (J : Finset V) := total (book g T) (B.lossAt R J)

theorem combined (hs : I ⊆ B.chosen R (style primary run J) J) :
    let M := B.folder R primary run
    p*B.earnings R (style primary run J) J + M.bill J (prizes g P h B.s B.tol) I ≤
      (p+2*ε)*g.bill (tree g P F J) + p*B.expenses R J + I.card*B.tol := by
  intro M
  have hx := total.le (A:=book g T) fun b hb => B.still_due R hb hs
  rw [total.scale,total.add,total.scale] at hx
  have he := M.left_over J I
  have hv : total (book g T) (B.money R primary run J I) =
      p*total (book g T) (B.pending R (style primary run J) J I) +
        sumOver g T (M.claimCost I J) + sumOver g T (fun _ U => M.missing J I U) := by
    unfold money
    rw [total.add,total.add,total.scale,total.over (f:=fun b => M.claimCost I J b.1 b.2),
      total.over (f:=fun b => M.missing J I b.2)]
  rw [hv] at hx
  unfold earnings expenses Docket.bill
  linarith only [hx,he,B.hold_price R hs]

end Brief
end
end R67.Era.Season.Scene
