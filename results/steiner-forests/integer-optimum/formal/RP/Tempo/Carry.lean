import RP.Tempo.Orbit
namespace Tempo.Bin.Carry
open Function

abbrev State := (ℕ × ℕ) × Bool × List Bool

def out (a b c : Bool) := xor (xor a b) c

def move (sub a b c : Bool) :=
  if sub then decide (a.toNat < b.toNat+c.toNat)
  else decide (2 ≤ a.toNat+b.toNat+c.toNat)

theorem truthAdd (a b c : Bool) :
    a.toNat+b.toNat+c.toNat=2*(move false a b c).toNat+(out a b c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

theorem truthSub (a b c : Bool) :
    a.toNat+2*(move true a b c).toNat=b.toNat+c.toNat+(out a b c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

def step (s : Bool) (r : State) : State :=
  let a := r.1.1
  let b := r.1.2
  ((a/2,b/2), move s a.bodd b.bodd r.2.1, out a.bodd b.bodd r.2.1 :: r.2.2)

def init (a b : ℕ) : State := ((a,b),false,[])
def recovered (l : List Bool) (q : ℕ) := l.reverse.foldr Nat.bit q
theorem restored (h : Bool) (l : List Bool) (q : ℕ) :
    recovered (h::l) q = recovered l (Nat.bit h q) := by
  simp [recovered,List.foldr_append]

def plus (r : State) := recovered r.2.2 (r.1.1+r.1.2+r.2.1.toNat)
def minus (r : State) := if r.1.1 < r.1.2+r.2.1.toNat then 0
  else recovered r.2.2 (r.1.1 - (r.1.2+r.2.1.toNat))

theorem sum (r : State) : plus (step false r)=plus r := by
  have ha := Nat.bodd_add_div2 r.1.1
  have hb := Nat.bodd_add_div2 r.1.2
  rw [Nat.div2_val] at ha hb
  have := truthAdd r.1.1.bodd r.1.2.bodd r.2.1
  simp only [plus,step,restored,Nat.bit_val]
  congr 1
  omega

theorem difference (r : State) : minus (step true r)=minus r := by
  have ha := Nat.bodd_add_div2 r.1.1
  have hb := Nat.bodd_add_div2 r.1.2
  rw [Nat.div2_val] at ha hb
  have ht := truthSub r.1.1.bodd r.1.2.bodd r.2.1
  have hm : (out r.1.1.bodd r.1.2.bodd r.2.1).toNat ≤ 1 := by
    cases (out r.1.1.bodd r.1.2.bodd r.2.1) <;> decide
  simp only [minus,step,restored,Nat.bit_val]
  split <;> split
  · rfl
  · omega
  · omega
  congr 1
  omega

theorem sizes (s : Bool) (a b n : ℕ) :
    let r := (step s)^[n] (init a b)
    rank r.1.1 ≤ rank a - n ∧ rank r.1.2 ≤ rank b - n ∧ r.2.2.length=n := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl,rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    have hl (z y : ℕ) (he : rank z ≤ rank y - n) : rank (z/2) ≤ rank y - (n+1) := by
      rcases shrink_width z with h|h
      · omega
      rw [h,Nat.zero_div,rank_zero]
      exact Nat.zero_le _
    exact ⟨hl _ _ ih.1,hl _ _ ih.2.1,congrArg Nat.succ ih.2.2⟩

def drive (s : Bool) (a b : ℕ) := (step s)^[rank a + rank b] (init a b)
theorem exhausted (s : Bool) (a b : ℕ) :
    (drive s a b).1.1=0 ∧ (drive s a b).1.2=0 := by
  obtain ⟨h,g,_⟩ := sizes s a b (rank a+rank b)
  have h0 {z : ℕ} (h : rank z ≤ 0) : z=0 := by
    rw [rank_iff,pow_zero] at h
    omega
  unfold drive
  exact ⟨h0 (h.trans (by omega)),h0 (g.trans (by omega))⟩

theorem add (a b : ℕ) :
    let r := drive false a b
    recovered r.2.2 r.2.1.toNat = a+b := by
  have h (n : ℕ) : plus ((step false)^[n] (init a b)) = a+b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',sum,ih]
  have he : plus (drive false a b)=a+b := h _
  obtain ⟨ha,hb⟩ := exhausted false a b
  simpa only [plus,ha,hb,Nat.zero_add] using he

theorem sub (a b : ℕ) :
    let r := drive true a b
    (if r.2.1 then 0 else recovered r.2.2 0) = a-b := by
  have h (n : ℕ) : minus ((step true)^[n] (init a b)) = a-b := by
    induction n with
    | zero => simp [minus,recovered,init];omega
    | succ n ih => rw [iterate_succ_apply',difference,ih]
  have he : minus (drive true a b)=a-b := h _
  obtain ⟨ha,hb⟩ := exhausted true a b
  cases hq : (drive true a b).2.1 <;> simpa [minus,ha,hb,hq] using he

end Tempo.Bin.Carry
