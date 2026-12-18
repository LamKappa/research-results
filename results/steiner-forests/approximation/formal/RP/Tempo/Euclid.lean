import RP.Tempo.Divide
namespace Tempo.Bin
open Function Cell
namespace Euclid

def turn (t : ℕ × ℕ) :=
  if t.2=0 then t else (t.2,t.1%t.2)
def step (t : ℕ × ℕ) := turn (turn t)

theorem correct (t : ℕ × ℕ) :
    (turn t).1.gcd (turn t).2 = t.1.gcd t.2 := by
  unfold turn
  split
  · exact rfl
  simp only
  rw [Nat.gcd_comm,← Nat.gcd_rec t.2 t.1,Nat.gcd_comm t.1]

theorem bounded (t : ℕ × ℕ) : max (turn t).1 (turn t).2 ≤ max t.1 t.2 := by
  unfold turn
  split
  · exact le_rfl
  exact max_le (le_max_right ..) ((Nat.mod_le ..).trans (le_max_left ..))

theorem down (t : ℕ × ℕ) : (step t).2 ≤ t.2/2 := by
  by_cases h : t.2 = 0
  · simp [step,turn,h]
  let u := t.1 % t.2
  have he : turn t=(t.2,u) := ite_eq_right h
  have hu : u<t.2 := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
  rw [step,he]
  simp only [turn]
  split
  · simp_all
  next h0 =>
    change t.2%u ≤ t.2/2
    by_cases hm : u≤t.2/2
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le.trans hm
    rw [Nat.mod_eq_sub_mod hu.le,Nat.mod_eq_of_lt (show t.2-u < u by omega)]
    omega

theorem width (a b n : ℕ) :
    let t := step^[n] (a,b)
    max t.1 t.2 ≤ max a b ∧ rank t.2 ≤ rank b - n ∧ t.1.gcd t.2 = a.gcd b := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl,rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    let r := step^[n] (a,b)
    refine ⟨(bounded _).trans ((bounded _).trans ih.1),?_,?_⟩
    · apply (rank_mono (down r)).trans
      have hr : rank r.2 ≤ rank b-n := ih.2.1
      rcases shrink_width r.2 with hl|hl
      · omega
      rw [hl,Nat.zero_div,rank_zero]
      exact Nat.zero_le _
    exact (correct _).trans ((correct _).trans ih.2.2)

theorem result (a b : ℕ) : (step^[rank b] (a,b)).1 = a.gcd b := by
  obtain ⟨_,he,hg⟩ := width a b (rank b)
  rw [Nat.sub_self,rank_iff,pow_zero] at he
  rw [show (step^[rank b] (a,b)).2=0 by omega,Nat.gcd_zero_right] at hg
  exact hg

end Euclid
variable {I : Type} {x : I → Cell} {a b : I → ℕ} {t : I → ℕ × ℕ}

theorem Easy.turn (h : Easy x t) : Easy x (fun i => Euclid.turn (t i)) :=
  h.snd.zero.ite h (h.snd.pair (h.fst.divmod h.snd).snd)

theorem Easy.gcd (ha : Easy x a) (hb : Easy x b) : Easy x (fun i => (a i).gcd (b i)) := by
  have he := (Small.const _ 1).add ((Small.const _ 4).mul (ha.rank.both hb.rank))
  have hr (i : I) (n : ℕ) (_ : n ≤ (b i).bits.length) :
      length (Euclid.step^[n] (a i,b i)) ≤
      1 + 4 * max (Tempo.Bin.rank (a i)) (Tempo.Bin.rank (b i)) := by
    let u := Euclid.step^[n] (a i,b i)
    have hh := (Euclid.width (a i) (b i) n).1
    have hx : Tempo.Bin.rank (max (a i) (b i)) ≤ max (Tempo.Bin.rank (a i)) (Tempo.Bin.rank (b i)) := by
      rcases le_total (a i) (b i) with h|h
      · rw [max_eq_right h];exact le_max_right ..
      rw [max_eq_left h];exact le_max_left ..
    have lo := (number_size u.1).2.trans (Nat.mul_le_mul_left 2
      ((rank_mono ((le_max_left ..).trans hh)).trans hx))
    have hi := (number_size u.2).2.trans (Nat.mul_le_mul_left 2
      ((rank_mono ((le_max_right ..).trans hh)).trans hx))
    change 1+length u.1+length u.2 ≤ _
    omega
  exact (hb.digits.orbit (f:=fun _ => Euclid.step) (ha.pair hb) he hr
    (fun _ _ h => h.turn.turn)).fst.post fun _ => Euclid.result ..

end Tempo.Bin
