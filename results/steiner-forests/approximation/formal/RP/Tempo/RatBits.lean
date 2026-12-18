import RP.Tempo.Signed
namespace Tempo.Bin
variable {I : Type} {x : I → Cell} {a b : I → ℚ}

namespace Easy
theorem parts (h : Easy x a) :
    Easy x (fun i => ((a i).num,(a i).den)) := h
theorem tuple {q : I → ℚ} (h : Easy x (fun i => (q i).num))
    (g : Easy x (fun i => (q i).den)) : Easy x q := h.pair g
theorem num (h : Easy x a) : Easy x (fun i => (a i).num) := h.parts.fst
theorem den (h : Easy x a) : Easy x (fun i => (a i).den) := h.parts.snd

theorem addRat (h : Easy x a) (g : Easy x b) :
    Easy x (fun i => a i + b i) := by
  have hp := (h.num.mulZ g.den.int).plusZ (g.num.mulZ h.den.int)
  have hq := h.den.times g.den
  have ht := hp.abs.gcd hq
  exact tuple ((hp.byNat ht).post fun _ => (Rat.num_add ..).symm)
    ((hq.divmod ht).fst.post fun _ => (Rat.den_add ..).symm)

theorem negRat (h : Easy x a) : Easy x (fun i => -a i) :=
  tuple (h.num.negZ.post fun _ => (Rat.num_neg_eq_neg_num _).symm)
    (h.den.post fun _ => (Rat.den_neg_eq_den _).symm)

theorem subRat (h : Easy x a) (g : Easy x b) : Easy x (fun i => a i-b i) :=
  (h.addRat g.negRat).post fun _ => (sub_eq_add_neg ..).symm

theorem mulRat (h : Easy x a) (g : Easy x b) :
    Easy x (fun i => a i * b i) := by
  have hp := h.num.mulZ g.num
  have hq := h.den.times g.den
  have ht := hp.abs.gcd hq
  exact tuple ((hp.byNat ht).post fun _ => (Rat.num_mul ..).symm)
    ((hq.divmod ht).fst.post fun _ => (Rat.den_mul ..).symm)

theorem invRat (h : Easy x a) : Easy x (fun i => (a i)⁻¹) := by
  have hp : Knows x (fun i => (a i).num=0) := h.num.abs.zero.iff fun _ => Int.natAbs_eq_zero
  exact tuple ((h.num.sign.mulZ h.den.int).post fun _ => (Rat.num_inv ..).symm)
    ((hp.ite (const x 1) h.num.abs).post fun _ => (Rat.den_inv ..).symm)

theorem divRat (h : Easy x a) (g : Easy x b) : Easy x (fun i => a i/b i) :=
  (h.mulRat g.invRat).post fun _ => (div_eq_mul_inv ..).symm

theorem castZ {t : I → ℤ} (h : Easy x t) :
    Easy x (fun i => (t i:ℚ)) := by
  apply tuple
  · exact h.post fun _ => by simp
  exact (const _ 1).post fun _ => by simp

theorem castQ {t : I → ℕ} (h : Easy x t) :
    Easy x (fun i => (t i:ℚ)) :=
  h.int.castZ.post (by simp)

theorem roundDown (h : Easy x a) : Easy x (fun i => ((a i).floor:ℚ)) :=
  (h.num.byNat h.den).castZ.post fun i => by rw [Rat.floor_def]

theorem leRat (h : Easy x a) (g : Easy x b) : Knows x (fun i => a i≤b i) :=
  (g.subRat h).num.negative.neg.iff fun _ =>
     not_lt.trans (Rat.num_nonneg.trans (Rat.le_iff_sub_nonneg _ _).symm)

theorem eqRat (h : Easy x a) (g : Easy x b) : Knows x (fun i => a i=b i) :=
  ((h.leRat g).and (g.leRat h)).iff fun _ => le_antisymm_iff.symm

theorem ltRat (h : Easy x a) (g : Easy x b) : Knows x (fun i => a i<b i) :=
  (g.leRat h).neg.iff fun _ => not_le

end Easy
end Tempo.Bin
