import RP.Tempo.Unwind

namespace Tempo.Bin
open Cell

def charge (p : Program) (w : Word) := (p.run .limbs w).2
def answer (p : Program) (w : Word) := (p.run .limbs w).1

/-- Uniform simulation over families with enough time for the actual
source execution. No supply of results for unevaluated branches. -/
def Supported (p : Program) :=
  ∀ ⦃I : Type⦄ ⦃x : I → Cell⦄ ⦃w : I → Word⦄, Easy x w →
      Small (scale x) (fun i => charge p (w i)) → Easy x (fun i => answer p (w i))

theorem Supported.scan {p : Program} (hp : Supported p) : Supported (.walk p) := by
  intro I x w h hw
  let e := fun i => first (w i)
  let b := fun i => first (rest (w i))
  let l := fun i => rest (rest (w i))
  let t := fun i => chunks (l i).length (l i)
  have he : Easy x e := h.firstField
  have hb : Easy x b := h.nextField.firstField
  have ht : Easy x t := h.nextField.nextField.cutWords
  have h0 (i : I) : answer (.walk p) (w i) = (t i).foldr (handle p (e i)) (b i) :=
    (unwound p (e i) (b i) (l i) (l i).length).1
  have h1 (i : I) : Paid p (e i) (b i) (t i) (charge (.walk p) (w i)) := by
    have hh := (unwound p (e i) (b i) (l i) (l i).length).2
    exact ⟨fun r hr => (hh.sizes r hr).trans (Nat.le_add_right ..),
      fun a r hr => (hh.calls a r hr).trans (Nat.le_add_right ..)⟩
  have h2 : Short x t b (fun i => handle p (e i)) := by
    apply Short.of_bound ((Small.const _ 3).mul hw)
    intro i s hs
    exact (size_word _).trans (Nat.mul_le_mul_left 3 ((h1 i).sizes s hs))
  refine (ht.iterate hb h2 ?_).post (fun i => (h0 i).symm)
  intro J j y r a z ha hz hs
  apply hp ((he.via r).tag (ha.tag hz))
  refine (Good.bound r).trans ((hw.pull j).mono ?_)
  intro i
  obtain ⟨q,hq,hh⟩ := hs i
  rw [hh]
  exact (h1 (j i)).calls _ _ hq

theorem simulation (p : Program) : Supported p := by
  induction p with
  | atom op =>
    intro I x w h _
    exact h.operation op
  | fork a b ha hb =>
    intro I x w h hw
    have hl := ha h (hw.mono fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..))
    have hr := hb h (hw.mono fun _ => (Nat.le_add_left ..).trans (Nat.le_add_right ..))
    exact hl.tag hr
  | seq a b ha hb =>
    intro I x w h hw
    have hl := ha h (hw.mono fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..))
    exact hb hl (hw.mono fun _ => (Nat.le_add_left ..).trans (Nat.le_add_right ..))
  | branch p a b hp ha hb =>
    intro I x w h hw
    have ht := hp h (hw.mono fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..))
    let u := fun i => answer p (w i)=[1]
    have hk : Knows x u := ht.wordEq (Easy.const _ [1])
    apply hk.cases
    · have cv : ∀ i : Subtype u,(p.run .limbs (w i)).1=[1] := fun i => i.property
      have h₀ := ha (h.restrict u) ((hw.pull Subtype.val).mono (by
        intro i
        simp only [charge,Program.run,pay,cv,ite_true]
        omega))
      apply h₀.post
      intro i
      simp only [answer,Program.run,pay,cv,ite_true]
    · have cv : ∀ i : Subtype (fun j => ¬u j),(p.run .limbs (w i)).1 ≠ [1] := fun i => i.property
      have h₀ := hb (h.restrict (fun i => ¬u i)) ((hw.pull Subtype.val).mono (by
        intro i
        simp only [charge,Program.run,pay,ite_eq_right (cv i)]
        omega))
      apply h₀.post
      intro i
      simp only [answer,Program.run,pay,ite_eq_right (cv i)]
  | walk a ha => exact ha.scan

end Tempo.Bin
