import RP.Tempo.Plus
namespace Tempo.Bin
open Cell
variable {I : Type} {x : I → Cell} {a b : I → ℕ}

def addBit (d : ℕ) (t : Bool) (r : ℕ) := 2*r + if t then d else 0

theorem bitmul (d : ℕ) (l : List Bool) :
    l.foldr (addBit d) 0=decode l*d := by
  induction l with
  | nil => simp [decode]
  | cons t l ih =>
    have he : decode (t::l)=Nat.bit t (decode l) := rfl
    rw [List.foldr_cons,ih,he,Nat.bit_val,addBit,Nat.add_mul,Nat.mul_assoc]
    cases t <;> simp

theorem Easy.times (ha : Easy x a) (hb : Easy x b) :
    Easy x (fun i => a i * b i) := by
  have ht : Short x (fun i => (a i).bits) (fun _ => 0) (fun i => addBit (b i)) := by
    apply Short.of_bound ((Small.const _ 2).mul (ha.rank.add hb.rank))
    intro i t hs
    rw [bitmul]
    exact (number_size _).2.trans (Nat.mul_le_mul_left _ ((rank_mul ..).trans
      (Nat.add_le_add_right ((fitDigits t).trans hs.length_le) _)))
  refine (ha.digits.iterate (Easy.const _ 0) ht ?_).post ?_
  swap
  · intro i;rw [bitmul,decode_bits]
  intro J j y r _ _ hc ht _
  exact ht.shl.plus (hc.bool.ite (hb.via r) (Easy.const _ 0))

def digitDiv (d : ℕ) (t : Bool) (r : ℕ × ℕ) :=
  let z := Nat.bit t r.2
  if d≤z then (Nat.bit true r.1,z-d) else (Nat.bit false r.1,z)

theorem bitdiv {d : ℕ} (hd : 0<d) (l : List Bool) :
    l.foldr (digitDiv d) (0,0)=(decode l / d,decode l % d) := by
  induction l with
  | nil => simp [decode]
  | cons t l ih =>
    have he : decode (t::l)=Nat.bit t (decode l) := rfl
    have ha := Nat.mod_add_div (decode l) d
    have hb := Nat.mod_lt (decode l) hd
    have ht : t.toNat≤1 := by cases t <;> decide
    rw [List.foldr_cons,ih,he]
    simp only [digitDiv,Nat.bit_val,Bool.toNat_true,Bool.toNat_false]
    split
    · have h : 2*(decode l%d)+t.toNat-d+d*(2*(decode l/d)+1) = 2*decode l+t.toNat := by
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm d 2]
        omega
      have h1 := (Nat.div_mod_unique hd).mpr ⟨h,by omega⟩
      exact Prod.ext h1.1.symm h1.2.symm
    · have h : 2*(decode l%d)+t.toNat+d*(2*(decode l/d)+0) = 2*decode l+t.toNat := by
        rw [Nat.add_zero,Nat.mul_left_comm d 2]
        omega
      have h1 := (Nat.div_mod_unique hd).mpr ⟨h,by omega⟩
      exact Prod.ext h1.1.symm h1.2.symm

theorem Easy.positiveDiv (ha : Easy x a) (hb : Easy x b) (hp : ∀ i, 0<b i) :
    Easy x (fun i => (a i/b i,a i%b i)) := by
  have ht : Short x (fun i => (a i).bits) (fun _ => (0,0)) (fun i => digitDiv (b i)) := by
    apply Short.of_bound ((Small.const _ 1).add ((Small.const _ 4).mul ha.rank))
    intro i t hs
    rw [bitdiv (hp i),lengthPair]
    have h1 := (number_size _).2.trans (Nat.mul_le_mul_left 2
      ((rank_mono (Nat.div_le_self (Tempo.Bin.decode t) (b i))).trans ((fitDigits t).trans hs.length_le)))
    have h2 := (number_size _).2.trans (Nat.mul_le_mul_left 2
      ((rank_mono (Nat.mod_le (Tempo.Bin.decode t) (b i))).trans ((fitDigits t).trans hs.length_le)))
    unfold Tempo.Bin.rank at *
    omega
  refine (ha.digits.iterate (Easy.const _ _) ht ?_).post ?_
  swap
  · intro i;rw [bitdiv (hp i),decode_bits]
  intro J j y r _ _ hq hz _
  have hu := hq.push hz.snd
  have hd := hb.via r
  exact (hd.le hu).ite (((Easy.const _ true).push hz.fst).pair (hu.minus hd))
    (((Easy.const _ false).push hz.fst).pair hu)

theorem Easy.divmod (ha : Easy x a) (hb : Easy x b) :
    Easy x (fun i => (a i/b i,a i%b i)) := by
  apply hb.zero.cases
  · exact ((Easy.const _ 0).pair (ha.pull _)).post fun i => by simp [i.property]
  exact (ha.pull _).positiveDiv (hb.pull _) fun i => Nat.pos_of_ne_zero i.property

end Tempo.Bin
