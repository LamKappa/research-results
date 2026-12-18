import RP.Tempo.Seed
import RP.SF85.Binary
namespace Tempo
open QCode R85

theorem code_width (m : Scale) (n k : ℕ) (e : k<2^n) : room m k≤n+4 := by
  have ht := log_le e.le
  change m.size [↑k] ≤ _
  rw [Scale.more,Scale.empty]
  cases m <;> simp [Scale.volume]
  omega

theorem Ready.readBits {I : Type} {x : I → Word} {m : Scale} {l : I → List Bool}
    (hl : Ready m x l) : Ready m x (fun i => Bin.decode (l i)) := by
  have ht : Tame m x (fun _ => 0) l (fun _ => Nat.bit) := by
    apply Tame.within (hl.lengthBound.add (Small.const _ 4))
    intro i t he
    exact (code_width m t.length (Bin.decode t)
      ((Bin.rank_iff ..).mp (Bin.fitDigits t))).trans (Nat.add_le_add_right he.length_le 4)
  apply hl.induct (Ready.fixed m x 0) ht
  intro J j y r a b ha hb _
  have hd := (Ready.fixed m y (2:ℕ)).mulNat hb
  exact (ha.flag.ite (hd.addNat (Ready.fixed m y 1)) hd).change
    fun i => by cases a i <;> rfl

namespace Source
open R85.Input R85.Wire

theorem little {n v : ℕ} (h : v<2^n) : Bin.decode (binary n v)=v := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero] at h
    obtain rfl : v=0 := by omega
    rfl
  | succ n ih =>
    have hv := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (show v < 2^n * 2 by rw [← pow_succ];exact h)
    rw [binary]
    change Nat.bit (decide (v%2=1)) (Bin.decode (binary n (v/2)))=_
    rw [ih hv]
    have := Nat.mod_add_div v 2
    rcases Nat.mod_two_eq_zero_or_one v with e|e
    · rw [e,show decide (0=1)=false by decide,Nat.bit_false];dsimp only;omega
    rw [e,decide_eq_true rfl,Nat.bit_true];dsimp only;omega

theorem roundTrip (l : List Bool) : binary l.length (Bin.decode l)=l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change binary (l.length+1) (Nat.bit a (Bin.decode l))=_
    rw [binary,Nat.bit_mod_two,Nat.bit_div_two,ih]
    cases a <;> rfl

def allSeeds (n : ℕ) : Fin (2^n) ≃ {l : List Bool // l.length=n} where
  toFun i := ⟨binary n i.val, binary_size ..⟩
  invFun l := ⟨Bin.decode l, (Bin.rank_iff ..).mp ((Bin.fitDigits _).trans_eq l.property)⟩
  left_inv i := Fin.ext (little i.isLt)
  right_inv l := by
    apply Subtype.ext
    change binary n (Bin.decode l.val)=l.val
    exact (congrArg (fun x => binary x (Bin.decode l.val)) l.property.symm).trans (roundTrip _)

end Source
end Tempo
