import StaticCore.BinaryDivision
namespace OnlineRTSP.Bit
open Stack

def division (v : Nat × Nat) := if v.2=0 then v else (v.2,v.1%v.2)
def twice (v : Nat × Nat) := division (division v)

theorem div_gcd (v : Nat × Nat) : Nat.gcd (division v).1 (division v).2=Nat.gcd v.1 v.2 := by
  unfold division;split
  · rfl
  · exact (Nat.gcd_comm _ _).trans ((Nat.gcd_rec _ _).symm.trans (Nat.gcd_comm _ _))

theorem div_max (v : Nat × Nat) {m : Nat} (h : v.1 ≤ m ∧ v.2 ≤ m) :
    (division v).1 ≤ m ∧ (division v).2 ≤ m := by
  unfold division;split
  · exact h
  · exact ⟨h.2,Nat.le_trans (Nat.mod_le ..) h.1⟩

theorem twice_half (v : Nat × Nat) : (twice v).2 ≤ v.2/2 := by
  rcases v with ⟨a,b⟩
  by_cases z : b=0
  · subst b;simp [twice,division]
  have e := Nat.mod_lt a (Nat.pos_of_ne_zero z)
  simp only [twice,division,z,ite_false]
  split
  · simp_all
  · rename_i p
    change b%(a%b) ≤ _
    by_cases h : a%b ≤ b/2
    · exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt b (Nat.pos_of_ne_zero p))) h
    · rw [Nat.mod_eq_sub_mod (by omega : a%b ≤ b),Nat.mod_eq_of_lt (by omega)]
      omega

theorem twice_exact (v : Nat × Nat) (k : Nat) :
    let w := repeatN twice v k
    Nat.gcd w.1 w.2=Nat.gcd v.1 v.2 ∧ w.2 ≤ v.2/2^k ∧ w.1 ≤ v.1+v.2 ∧ w.2 ≤ v.1+v.2 := by
  induction k with
  | zero => simp [repeatN]
  | succ k ih =>
    dsimp only at ih
    let u := repeatN twice v k
    have cap := div_max _ (div_max _ ih.2.2)
    rw [repeatN]
    refine ⟨(div_gcd (division u)).trans ((div_gcd u).trans ih.1),?_,cap⟩
    rw [Nat.pow_succ,←Nat.div_div_eq_div_mul]
    exact Nat.le_trans (twice_half u) (Nat.div_le_div_right ih.2.1)

theorem compute_gcd (a b : Nat) :
    (repeatN twice (a,b) (binary b).length).1=a.gcd b := by
  have h := twice_exact (a,b) (binary b).length
  dsimp only at h
  rw [Nat.div_eq_of_lt (binary_lt _)] at h
  rw [←h.1,Nat.eq_zero_of_le_zero h.2.1,Nat.gcd_zero_right]

variable {I : Type} {N : I → Nat} {s : I → Expr} {a b : I → Nat}
theorem Ready.division {v : I → Nat × Nat} (h : Ready N s v) :
    Ready N s (fun i => Bit.division (v i)) :=
  (h.snd.zero.ite h (h.snd.pair (h.fst.mod h.snd))).same (fun i => by simp [Bit.division])

theorem Ready.gcd (h : Ready N s a) (g : Ready N s b) :
    Ready N s (fun i => (a i).gcd (b i)) := by
  have m := ((Bounded.const N 8).times (h.add g).digits).plus (Bounded.const N 3)
  have r := g.binary.repeatN (h.pair g) (fun _ => twice) m
    (fun i k _ => pair_cap (twice_exact (a i,b i) k).2.2.1 (twice_exact (a i,b i) k).2.2.2)
    (fun _ _ t _ => t.division.division)
  exact r.fst.same (fun i => compute_gcd (a i) (b i))

end OnlineRTSP.Bit
