import Candidate.TableChain

/-! Interpreting the endpoint inequalities. The vectors are exact data from
    the two endpoints. No equality between the endpoint data and the cost
    of a physical experiment is imported. -/
namespace OnlineRTSP.Pricing

def unitX (x : Nat) : Rat := (x:Rat)/1000000
def alpha : Rat := 259999/2000000
def period (rho : Nat) (x : Rat) : Rat := x+(3*(rho:Rat))/2000
def base (rho : Nat) (x : Rat) := period rho x * (1/2-alpha*(1+x))
def cap (rho : Nat) (x : Rat) := (1+alpha)*period rho x

def revenue (g n : Nat) (s : Side) : Rat :=
  ((3*(g:Rat)+2*(s.income:Rat))*(n:Rat) - ((cells s.prices).sum : Rat)) /
    (2000000000*(n:Rat))

def pressure (g e : Nat) (s : Side) : Rat :=
  (((cells s.prices).headD 0:Rat) + 2*(s.surcharge:Rat) + (e:Rat) - 3*(g:Rat))/2000000000

theorem ncast_le {i j : Nat} (h : i ≤ j) : (i:Rat) ≤ (j:Rat) := Rat.natCast_le_natCast.mpr h

theorem ends {s : Side} {x w rho g e n : Nat} (hn : 0 < n)
    (ok : endCheck s x w rho g e n = true) :
    (cells s.prices).length = n ∧
    base rho (unitX x) + alpha * (unitX w/8) * (unitX w/8) ≤ revenue g n s ∧
    pressure g e s ≤ cap rho (unitX x) := by
  simp only [endCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨len,v⟩,wok⟩ := ok
  have hp := ncast_le wok
  have hv := ncast_le v
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,peak_spec,gross_spec] at hp hv
  refine ⟨(cells_width _).trans len,?_,?_⟩
  · have pos : 0 < 2000000000*(n:Rat) := Rat.mul_pos (by grind) (Rat.natCast_pos.mpr hn)
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [revenue,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    unfold base alpha period unitX
    grind
  · unfold pressure cap alpha period unitX
    grind

theorem chain_verified {l : List Region} {a : Nat} (h : chain a l = true) :
    ∀ v ∈ l, verified v = true := by
  induction l generalizing a with
  | nil => simp
  | cons v vs ih =>
    simp only [chain,Bool.and_eq_true] at h
    intro q mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact h.1.2
    · exact ih h.2 _ m

theorem x_mono {i j : Nat} (h : i ≤ j) : unitX i ≤ unitX j := by
  have := ncast_le h
  unfold unitX;grind

theorem valid_region {v : Region} (h : verified v = true) :
    0 < v.n ∧ 0 < v.rho ∧ v.lo < upper v ∧ upper v ≤ 3000000 ∧
    endCheck v.left v.lo (upper v-v.lo) v.rho v.credited v.premium v.n = true ∧
    endCheck (rightSide v) (upper v) (7*(upper v-v.lo))
      v.rho v.credited v.premium v.n = true := by
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,?_,?_,h.1.2,h.2⟩
  · unfold upper;split <;> omega
  · unfold upper;split <;> omega

theorem chain_covers {l : List Region} {a : Nat} (h : chain a l = true)
    {x : Rat} (lwr : unitX a ≤ x) (upr : x < unitX 3000000) :
    ∃ v ∈ l, unitX v.lo ≤ x ∧ x ≤ unitX (upper v) := by
  induction l generalizing a with
  | nil =>
    simp only [chain,beq_iff_eq] at h
    grind
  | cons v vs ih =>
    simp only [chain,Bool.and_eq_true,beq_iff_eq] at h
    by_cases m : x ≤ unitX (upper v)
    · exact ⟨v,List.mem_cons_self ..,h.1.1 ▸ lwr,m⟩
    · obtain ⟨u,mem,a,b⟩ := ih h.2 (by grind)
      exact ⟨u,.tail _ mem,a,b⟩

end OnlineRTSP.Pricing
