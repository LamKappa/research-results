import BOne.MaskOrder

/-! Compute the tested positions and the two colours from the
loop counter. No address compaction is made before a child run. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {n : X → ℕ} {a : X → Single} 

variable {u : (x : X) → Job (n x)}

structure Visit (C : Context X) (n : X → ℕ) (u : (x : X) → Job (n x)) : Prop where
  fst : NatFast C (fun x => (u x).1.1.val)
  snd : NatFast C (fun x => (u x).1.2.val)
  masks : Static C (fun x => (u x).2)

theorem Visit.pull (v : Visit C n u) (e : Embeds E C π) :
    Visit E (n ∘ π) (fun y => u (π y)) :=
  ⟨e.nat v.fst,e.nat v.snd,v.masks.pull e⟩

theorem numbered (w : Width C (fun x => width (n x))) (j : (x : X) → Fin (qty (n x)))
    (a : NatFast C (fun x => (j x).val)) :
    Visit C n (fun x => jobAt (j x)) := by
  have t := a.div (NatFast.const C 16)
  have z : Static C (fun x => ((finProdFinEquiv
      (m:=width (n x)*width (n x)) (n:=16)).symm (j x)).2) :=
    Static.decode Fin.val Fin.val_injective (a.mod (.const C 16) fun _ => by decide)
  exact ⟨t.div w.read,t.mod w.read (fun _ => Nat.succ_pos _),z.map pairAt⟩

theorem Source.jobCount (h : Source C n a κ w) :
    NatFast C (fun x => qty (n x)) ∧ Tiny C.n (fun x => qty (n x)) :=
  let j := h.width
  ⟨(j.read.mul j.read).mul (.const _ 16),(j.short.tiny.mul j.short.tiny).mul (.const _ 16)⟩

theorem Visit.check (v : Visit C n u) (h : Width C (fun x => width (n x)))
    {d : X → ℕ} {k : (x : X) → Fin (d x)} (b : NatFast C (fun x => (k x).val)) :
    Tests C (fun x => usable (u x) (k x)) := by
  have c := color (n:=n) (r:=fun x => (u x).1) (j:=k) h v.fst v.snd b
  exact ((v.masks.pair c).test (fun z => z.1.1 ≠ z.1.2 ∧ z.2 ≠ z.1.1 ∧ z.2 ≠ z.1.2)).change
    fun _ => Iff.rfl

theorem Source.mask (h : Source C n a κ w) (v : Visit C n u)
    (f : Tone × Tone → Tone) :
    Fill.Local C (fun x => (a x).len) (fun x => (a x).mask (u x).1 (f (u x).2)) := by
  intro Y E π e j hj
  have r := v.pull e
  have s := color (n:=n ∘ π) (r:=fun y => (u (π y)).1) (j:=j) (h.width.pull e) r.fst r.snd hj
  have t := (s.pair r.masks).test (fun v => v.1 = f v.2)
  exact ((Ram.Fast.const E 4).mul (h.value e j hj)).add
    (Ram.Fast.ite t (.const _ 0) (.const _ 1))

theorem masked_read (h : Source C n a κ w) (v : Visit C n u) :
    Child.Source C n (fun x => (a x).paint (u x)) := by
  refine ⟨h.size,h.length,h.length,h.length,h.mask v Prod.fst,h.mask v Prod.snd,?_,h.f,h.g⟩
  intro Y E π e j hj
  exact (Ram.Fast.const E (-4)).mul (h.value e j hj)

end BOne.Single
