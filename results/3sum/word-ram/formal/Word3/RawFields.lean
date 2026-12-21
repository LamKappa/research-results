import Word3.RawRead
import Word3.Schedule
import Word3.ProbeSigned

/-! Every source and weight slot, and each variable dimension read by
the projection and translation stages. -/
set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C : Context X} {inst : X → Instance} {κ h : ℕ}

theorem Raw.colA (r : Raw C inst κ h) :
    Fill.Local C (fun x => (inst x).a) (fun x => (inst x).A) := by
  intro Y E π emb i hi
  have t := r.pull emb
  apply t.fetch (hi.add (NatFast.const E 4))
  · intro y
    have hl : (i y).val < E.n y := (i y).isLt.trans_le (t.valid y).lengthA
    unfold inputWords;omega
  · exact fun y => (t.valid y).tapeA (i y)
  · exact ⟨κ,fun y => ((t.valid y).valuesA (i y)).trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem Raw.colB (r : Raw C inst κ h) :
    Fill.Local C (fun x => (inst x).b) (fun x => (inst x).B) := by
  intro Y E π emb i hi
  have t := r.pull emb
  apply t.fetch ((((NatFast.const E 2).mul t.size).add hi).add (NatFast.const E 4))
  · intro y
    have hl : (i y).val < E.n y := (i y).isLt.trans_le (t.valid y).lengthB
    unfold inputWords;omega
  · exact fun y => (t.valid y).tapeB (i y)
  · exact ⟨κ,fun y => ((t.valid y).valuesB (i y)).trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem Raw.colC (r : Raw C inst κ h) :
    Fill.Local C (fun x => (inst x).c) (fun x => (inst x).C) := by
  intro Y E π emb i hi
  have t := r.pull emb
  apply t.fetch ((((NatFast.const E 4).mul t.size).add hi).add (NatFast.const E 4))
  · intro y
    have hl : (i y).val < E.n y := (i y).isLt.trans_le (t.valid y).lengthC
    unfold inputWords;omega
  · exact fun y => (t.valid y).tapeC (i y)
  · exact ⟨κ,fun y => ((t.valid y).valuesC (i y)).trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem Raw.colf (r : Raw C inst κ h) :
    Fill.Local C (fun x => (inst x).a) (fun x => (inst x).f) := by
  intro Y E π emb i hi
  have t := r.pull emb
  apply t.fetch ((t.size.add hi).add (NatFast.const E 4))
  · intro y
    have hl : (i y).val < E.n y := (i y).isLt.trans_le (t.valid y).lengthA
    unfold inputWords;omega
  · exact fun y => (t.valid y).tapef (i y)
  · exact ⟨h,fun y => ((t.valid y).weightsA (i y))⟩

theorem Raw.colg (r : Raw C inst κ h) :
    Fill.Local C (fun x => (inst x).b) (fun x => (inst x).g) := by
  intro Y E π emb i hi
  have t := r.pull emb
  apply t.fetch ((((NatFast.const E 3).mul t.size).add hi).add (NatFast.const E 4))
  · intro y
    have hl : (i y).val < E.n y := (i y).isLt.trans_le (t.valid y).lengthB
    unfold inputWords;omega
  · exact fun y => (t.valid y).tapeg (i y)
  · exact ⟨h,fun y => ((t.valid y).weightsB (i y))⟩

theorem Raw.internal (r : Raw C inst κ h) :
    Width C (fun x => Scale.internal κ (C.n x)) :=
  Width.log ((NatFast.const C 4).mul (r.size.pow κ)) (Scale.base_ge κ)

theorem Width.outer {p m k : ℕ} (cfg : Scale.Settings κ p m k) (n : NatFast C C.n) :
    Width C (fun x => Scale.outer m k (C.n x)) := by
  have hu : 1 < Scale.unit m k := Nat.one_lt_pow (Nat.mul_ne_zero cfg.mpos.ne' cfg.chosen.ne')
    (by decide)
  exact Width.clog n (Nat.one_lt_pow (by decide : Scale.reserve ≠ 0) hu)

theorem Width.directRows {p m : ℕ} {a : X → ℕ} (ha : Width C a) :
    Width C (fun x => Probe.Axes.directRows p m (a x)) :=
  ha.left (Scale.len p m Scale.S)

theorem Width.bitsPer {p m : ℕ} {a : X → ℕ} (ha : Width C a) :
    Width C (fun x => Probe.Axes.bitsPer p m (a x)) :=
  (ha.directRows (p:=p) (m:=m)).right (Nat.log 2 p)

end Word3.Ram
