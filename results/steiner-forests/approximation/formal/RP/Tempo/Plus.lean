import RP.Tempo.Carry
namespace Tempo.Bin
open Function Cell
variable {I : Type} {x : I → Cell} {a b : I → ℕ}

section
open Carry
theorem bounded_step (s : Bool) (a b n : ℕ) (hn : n≤rank a+rank b) :
    length ((step s)^[n] (init a b)) ≤ 4+4*(rank a+rank b) := by
  let r := (step s)^[n] (init a b)
  obtain ⟨h1,h2,h3⟩ := sizes s a b n
  have hl := number_size r.1.1
  have hr := number_size r.1.2
  have hc := digitSize r.2.1
  have hm := account (l:=r.2.2) (n:=1) fun a _ => digitSize a
  change rank r.1.1 ≤ rank a - n at h1
  change rank r.1.2 ≤ rank b - n at h2
  change r.2.2.length=n at h3
  change 1+(1+length r.1.1+length r.1.2)+(1+length r.2.1+length r.2.2) ≤ _
  omega

theorem Easy.roll {r : I → State} (h : Easy x r) (s : Bool) :
    Easy x (fun i => step s (r i)) :=
  (h.fst.fst.half.pair h.fst.snd.half).pair
    ((h.fst.fst.lowBit.gate3 h.fst.snd.lowBit h.snd.fst (move s)).pair
      ((h.fst.fst.lowBit.gate3 h.fst.snd.lowBit h.snd.fst out).cons h.snd.snd))

theorem Easy.drive (ha : Easy x a) (hb : Easy x b) (s : Bool) :
    Easy x (fun i => Carry.drive s (a i) (b i)) := by
  have he := ha.digits.append hb.digits
  have hs := (ha.pair hb).pair (Easy.const x (false,([]:List Bool)))
  have hn := (Small.const _ 4).add ((Small.const _ 4).mul (ha.rank.add hb.rank))
  apply (he.orbit (f:=fun _ => step s) hs hn ?_
    (fun _ _ h => h.roll s)).post
  · intro i;rw [List.length_append];rfl
  intro i n en
  rw [List.length_append] at en
  exact bounded_step s (a i) (b i) n en
end

namespace Easy
theorem plus (ha : Easy x a) (hb : Easy x b) :
    Easy x (fun i => a i+b i) := by
  have h := ha.drive hb false
  exact (h.snd.snd.reverse.packWith (h.snd.fst.switch Bool.toNat)).post
    fun i => Carry.add (a i) (b i)

theorem minus (ha : Easy x a) (hb : Easy x b) :
    Easy x (fun i => a i-b i) := by
  have h := ha.drive hb true
  exact (h.snd.fst.bool.ite (const _ 0) (h.snd.snd.reverse.packWith (const _ 0))).post
    fun i => Carry.sub (a i) (b i)

theorem le (ha : Easy x a) (hb : Easy x b) : Knows x (fun i => a i ≤ b i) :=
  (ha.minus hb).zero.iff fun _ => Nat.sub_eq_zero_iff_le

theorem lt (ha : Easy x a) (hb : Easy x b) : Knows x (fun i => a i < b i) :=
  (hb.le ha).neg.iff fun _ => not_le

theorem equal (ha : Easy x a) (hb : Easy x b) : Knows x (fun i => a i = b i) :=
  ((ha.le hb).and (hb.le ha)).iff fun _ => le_antisymm_iff.symm

theorem succ (ha : Easy x a) : Easy x (fun i => a i+1) :=
  ha.plus (const _ 1)

theorem pred (ha : Easy x a) : Easy x (fun i => a i-1) :=
  ha.minus (const _ 1)
end Easy
end Tempo.Bin
