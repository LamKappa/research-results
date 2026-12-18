import RP.Tempo.Euclid

namespace Tempo.Bin
open Cell
instance : Form ℤ := ⟨fun z => enc (decide (z<0),z.natAbs)⟩
instance : Form ℚ := ⟨fun q => enc (q.num,q.den)⟩

variable {I : Type} {x : I → Cell} {a b : I → ℤ} {n d : I → ℕ}

theorem encode_sub (n d : ℕ) :
    enc ((n:ℤ)-(d:ℤ)) = enc (decide (n<d), (n-d)+(d-n)) := by
  change enc (decide ((n:ℤ)-(d:ℤ)<0),((n:ℤ)-(d:ℤ)).natAbs)=_
  congr 2
  · simp [sub_neg]
  · omega

namespace Easy
theorem asParts (h : Easy x a) : Easy x (fun i => (decide (a i<0),(a i).natAbs)) := h

theorem negative (h : Easy x a) : Knows x (fun i => a i<0) :=
  h.asParts.fst.bool.iff (fun _ => by simp)

theorem abs (h : Easy x a) : Easy x (fun i => (a i).natAbs) := h.asParts.snd

theorem ofDiff (h : Easy x n) (g : Easy x d) :
    Easy x (fun i => (n i:ℤ)-(d i:ℤ)) := by
  have h0 : Easy x (fun i => decide (n i<d i)) := (h.lt g).out.post fun _ => (bit_eq _).symm
  exact (h0.pair ((h.minus g).plus (g.minus h))).get.post fun _ => (encode_sub ..).symm

theorem int (h : Easy x n) : Easy x (fun i => (n i:ℤ)) :=
  (h.ofDiff (const x 0)).post fun i => by simp

theorem positive (h : Easy x a) : Easy x (fun i => (a i).toNat) :=
  (h.negative.ite (const x 0) h.abs).post fun i => by split <;> omega

theorem magnitude (h : Easy x a) : Easy x (fun i => (-(a i)).toNat) :=
  (h.negative.ite h.abs (const x 0)).post fun i => by split <;> omega

theorem negZ (h : Easy x a) : Easy x (fun i => -(a i)) :=
  (h.magnitude.ofDiff h.positive).post fun i => by omega

theorem plusZ (h : Easy x a) (g : Easy x b) : Easy x (fun i => a i+b i) :=
  ((h.positive.plus g.positive).ofDiff (h.magnitude.plus g.magnitude)).post fun i => by omega

theorem mulZ (h : Easy x a) (g : Easy x b) : Easy x (fun i => a i*b i) := by
  have hp := (h.positive.times g.positive).plus (h.magnitude.times g.magnitude)
  have hn := (h.positive.times g.magnitude).plus (h.magnitude.times g.positive)
  apply (hp.ofDiff hn).post
  intro i
  conv_rhs =>
    rw [← Int.toNat_sub_toNat_neg (a i),← Int.toNat_sub_toNat_neg (b i)]
  push_cast
  ring

theorem sign (h : Easy x a) : Easy x (fun i => (a i).sign) := by
  have ht := h.abs.zero
  apply (h.negative.ite (const x (-1:ℤ)) (ht.ite (const x 0) (const x 1))).post
  intro i
  split
  · exact (Int.sign_eq_neg_one_of_neg ‹_›).symm
  split
  · have he : a i=0 := by omega
    simp [he]
  exact (Int.sign_eq_one_of_pos (by omega)).symm

theorem byNat (h : Easy x a) (g : Easy x d) : Easy x (fun i => a i/(d i:ℤ)) := by
  have hp := (h.abs.divmod g).fst.int
  have hn := (h.abs.pred.divmod g).fst.succ.int.negZ
  apply (g.zero.ite (const x (0:ℤ)) (h.negative.ite hn hp)).post
  intro i
  cases hd : d i with
  | zero => simp
  | succ v =>
    cases ha : a i with
    | ofNat a =>
      rw [ite_eq_right (show v+1≠0 by omega),ite_eq_right (show ¬Int.ofNat a<0 from not_lt.mpr (Int.natCast_nonneg a))]
      exact Int.natCast_ediv a (v+1)
    | negSucc a =>
      rw [ite_eq_right (show v+1≠0 by omega),ite_eq_left (show Int.negSucc a<0 by omega),
        Int.negSucc_ediv_ofNat_succ]
      exact (by change -((↑(a/(v+1))+1):ℤ)=_;rw [Int.negSucc_eq])

end Easy
end Tempo.Bin
