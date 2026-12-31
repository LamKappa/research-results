import RP.SF167.Lineage

/-! One fixed name of each owner throughout all positive eras. No choice
depending on a requested meeting or on the order of auction replies. -/
namespace R65.Ledger.Rails
noncomputable section
open R67 R67.Era R67.Era.Season R67.Era.Season.Tracks R67.Clusters Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {Y s t : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {J J' K L U C : Finset V} {i : Mask D} {d : D}
    {p : Finset V → D} {u v w : Bool}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)

def Last (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (p : Finset V → D) :=
  ∀ J,(∃ r ∈ T,0 < count g P F r J) → finalMask g P F T J (p J) ≠ 0

def wire (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (p : Finset V → D) : Tour V :=
  fun J b => if b = true ∧ (∃ r ∈ T,0 < count g P F r J) then
    (g.ask (p J)).2 else (g.ask (p J)).1

include hc in
theorem choose [Nonempty D] : ∃ p,Last g P F T p := by
  have hx (J : Finset V) : ∃ d, (∃ r ∈ T,0 < count g P F r J) →
      finalMask g P F T J d ≠ 0 := by
    by_cases hJ : ∃ r ∈ T,0 < count g P F r J
    · obtain ⟨d,hd,he,_⟩ := last_active hc hJ
      exact ⟨d,fun _ => last_iff.mpr ⟨hd,he⟩⟩
    · exact ⟨Classical.arbitrary _,fun h => (hJ h).elim⟩
  exact Classical.axiomOfChoice hx

theorem at_title (g : Net V E D) (r : Era V E) (p : Finset V → D) (J : Finset V) :
    post g r (wire g P F T p J u) ∈ positions g r (p J) := by
  unfold wire
  split
  · exact mem_insert_of_mem (mem_singleton_self _)
  · exact mem_insert_self _ _

variable (hp : Last g P F T p)
include hc hp

theorem here (hr : r ∈ T) (hj : 0 < count g P F r J) :
    waits g r (p J) := by
  have he := hp J ⟨_,hr,hj⟩
  rw [wait_test hc hr,(last_iff.mp he).2]
  exact owner_age hc hr hj

theorem owns (hr : r ∈ T) (hj : 0 < count g P F r J) (u : Bool) :
    post g r (wire g P F T p J u) ∈ traffic g P F r J :=
  owner_row.mpr ⟨p J,(last_iff.mp (hp J ⟨_,hr,hj⟩)).1,
    here hc hp hr hj,at_title ..⟩

theorem aligned : traces g P F T (wire g P F T p) := by
  intro J
  constructor
  · intro r hr hJ
    refine ⟨owns hc hp hr hJ.1,?_⟩
    have ha : ∃ z ∈ T,0 < count g P F z J := ⟨r,hr,hJ.1⟩
    simp only [wire,Bool.false_eq_true,false_and,ite_false,true_and,ha,ite_true]
    exact fun he => here hc hp hr hJ.1 (g.block_eq.mp he)
  intro q hq ht u v
  by_cases hn : ∃ r ∈ T,0 < count g P F r J
  · have hx : ¬waits g q (p J) := by
      rw [wait_test hc hq,(last_iff.mp (hp _ hn)).2]
      exact not_le.mpr ht
    have he := g.block_eq.mpr (not_not.mp hx)
    cases u <;> cases v <;> simp [wire,post,hn,he]
  simp [wire,hn]

end
end R65.Ledger.Rails
