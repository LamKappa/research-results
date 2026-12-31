import RP.Tempo.Simulate
namespace Tempo.Bin
open Cell

theorem log_rank (n : ℕ) : n.log2 ≤ length n := by
  by_cases hn : n=0
  · simp [hn]
  exact ((Nat.log2_lt hn).mpr (power n)).le.trans (number_size n).1

theorem amount_rat (q : ℚ) : Scale.limbs.volume q ≤ 2*length q := by
  change 4+q.num.natAbs.log2+q.den.log2 ≤
    2*(1+(1+length (decide (q.num<0))+length q.num.natAbs)+length q.den)
  have := log_rank q.num.natAbs
  have := log_rank q.den
  omega

theorem amount_word (w : Word) : Scale.limbs.size w ≤ 2*length w := by
  induction w with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [Scale.more,lengthCons]
    have := amount_rat a
    omega

theorem compiled {I : Type} {w u : I → Word} (h : Fast .limbs w u) :
    ∃ c : Code, ∃ e : ℕ, ∀ i,
      (c.run (enc (w i))).1=enc (u i) ∧
      (c.run (enc (w i))).2 ≤ (Scale.limbs.size (w i)+2)^e := by
  obtain ⟨p,hp,b⟩ := h
  let x := fun i => enc (w i)
  have hspeed : Small (scale x) (fun i => charge p (w i)) := by
    apply Small.trans _ b
    exact ((Small.const _ 2).mul (Small.refl _)).mono (fun i => amount_word _)
  have hw : Easy x w := Good.self _
  have he := (simulation _ hw hspeed).post hp
  obtain ⟨c,hc,hs⟩ := he.get
  have hv : Small (fun i => Scale.limbs.size (w i)) (scale x) :=
    ((Small.const _ 3).mul (Small.refl _)).mono (fun i => size_word _)
  obtain ⟨e,hb⟩ := hv.trans hs
  exact ⟨c,e,fun i => ⟨hc i,hb i⟩⟩

theorem binProgram {I : Type} {w u : I → Word} (h : Fast .limbs w u) :
    Good (fun i => enc (w i)) (fun i => enc (u i)) := by
  obtain ⟨c,e,he⟩ := compiled h
  refine ⟨c,fun i => (he i).1,?_⟩
  refine Small.trans (f:=fun i => Scale.limbs.size (w i))
    (((Small.const _ 2).mul (Small.refl _)).mono (fun _ => amount_word _)) ?_
  exact ⟨e,fun i => (he i).2⟩

variable {α : Type} [Form α]
theorem inj_list (hc : Function.Injective (enc (α:=α))) :
    Function.Injective (enc (α:=List α)) := by
  intro l s
  induction l generalizing s with
  | nil => cases s <;> simp
  | cons a t ih =>
    cases s with
    | nil => simp
    | cons b l =>
      intro h
      obtain ⟨h₁,h₂⟩ := node.inj h
      exact congrArg₂ List.cons (hc h₁) (ih h₂)

theorem inj_nat : Function.Injective (enc (α:=ℕ)) := by
  have hb : Function.Injective (enc (α:=Bool)) := by
    intro a b;cases a <;> cases b <;> simp
  intro a b h
  exact (decode_bits a).symm.trans ((congrArg decode (inj_list hb h)).trans (decode_bits b))

theorem inj_int : Function.Injective (enc (α:=ℤ)) := by
  intro a b h
  obtain ⟨h₁,h₂⟩ := node.inj h
  have ha : a.natAbs=b.natAbs := inj_nat h₂
  have he : (a < 0) ↔ b < 0 := by
    have hh := congrArg Cell.yes h₁
    change (enc (decide (a<0))).yes=(enc (decide (b<0))).yes at hh
    simpa using hh
  omega

theorem inj_rat : Function.Injective (enc (α:=ℚ)) := by
  intro a b h
  obtain ⟨h₁,h₂⟩ := node.inj h
  exact Rat.ext (inj_int h₁) (inj_nat h₂)

theorem inj_wire {x y : Word} (h : (enc x).wire=(enc y).wire) : x=y :=
  inj_list inj_rat (Cell.injective h)
end Tempo.Bin
