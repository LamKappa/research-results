import BOne.FindBuild

/- Adapted from Word3/ResolveReady.lean in W1 for the B1 integer design. -/

/-! Interface passed to every per-target scan. Lengths and entries
    come from the committed lists in working memory. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {V : X → View T w}

variable {W N B : X → ℕ}

structure Short (C : Context X) {N : X → ℕ} (xs : (x : X) → List (Fin (N x))) : Prop where
  len : NatFast C (fun x => (xs x).length)
  item : ReadEach C (fun x => (xs x).length) (fun x i => ((xs x).get i).val)

theorem Short.pull {xs : (x : X) → List (Fin (N x))} (h : Short C xs) (e : Embeds E C π) :
    Short E (N:=fun y => N (π y)) (fun y => xs (π y)) :=
  ⟨e.nat h.len,fun s j hj => h.item (e.chain s) j hj⟩

theorem short_read {P : (x : X) → Fin (N x) → Bool}
    (hn : NatFast C N) (hb : NatFast C B)
    (hv : ∀ {x D r}, C.ready x D r → B x+1+N x ≤ D.words ∧ Sifted B P x r) :
    Short C (fun x => (List.finRange (N x)).filter (P x)) := by
  let us := fun x => (List.finRange (N x)).filter (P x)
  have hl : ∀ x, (us x).length ≤ N x := fun _ =>
    (List.length_filter_le ..).trans (by simp)
  constructor
  · apply NatFast.load hb _ (hn.word.of_le hl)
    intro x D r hr
    exact ⟨by have := (hv hr).1;omega,(hv hr).2.1⟩
  intro Y E π e j hj
  apply NatFast.load (((e.nat hb).add (NatFast.const E 1)).add hj)
  · intro y D m h
    obtain ⟨h₁,_,h₂⟩ := hv (e.ready h)
    have l : (j y).val < N (π y) := (j y).isLt.trans_le (hl _)
    exact ⟨by omega,h₂ _ (j y).isLt⟩
  exact (e.bound hn.word).of_le (fun y => ((us (π y)).get (j y)).isLt.le)

structure Ready (C : Context X) (V : X → View T w) : Prop where
  data : Reads C V
  listA : Short C (N:=fun x => (V x).inst.a) (fun x => (V x).droppedA)
  listB : Short C (N:=fun x => (V x).inst.b) (fun x => (V x).droppedB)
  dirA : ∃ i, Source.First C 2 (N:=fun x => (V x).inst.a) (fun x => (V x).aCodes) i
  dirB : ∃ i, Source.First C 2 (N:=fun x => (V x).inst.b) (fun x => (V x).bCodes) i

theorem Ready.pull (h : Ready C V) (e : Embeds E C π) : Ready E (fun y => V (π y)) := by
  obtain ⟨i,hi⟩ := h.dirA
  obtain ⟨j,hj⟩ := h.dirB
  exact ⟨h.data.pull e,h.listA.pull e,h.listB.pull e,⟨_,hi.pullBOne e⟩,⟨_,hj.pullBOne e⟩⟩

theorem Build.complete (b : Build C V W) : Ready b.prepared V := by
  have r := b.reads
  have h (x : X) := order (W x) (C.n x)
  refine ⟨r,?_,?_,?_,?_⟩
  · apply short_read (P:=fun x => (V x).removeA) r.raw.left (b.previous.nat b.read)
    intro x D m g
    have := b.space.high g.1
    have := h x
    have := b.roomA x
    exact ⟨by simp only [id_eq]; omega,g.2.1.1⟩
  · apply short_read (P:=fun x => (V x).removeB) r.raw.right (b.previous.nat b.cursor)
    intro x D m g
    have := b.space.high g.1
    have := h x
    have := b.roomB x
    exact ⟨by simp only [id_eq]; omega,g.2.1.2⟩
  · refine ⟨_,available_index r.labelsA (b.previous.nat b.locA) ?_ ?_⟩
    · exact fun x => (b.space.low x).2.trans ((h x).1.trans (h x).2.1)
    exact fun {x _ _} g => ⟨(h x).2.2.2.trans (b.space.high g.1),g.2.2.1⟩
  · refine ⟨_,available_index r.labelsB (b.previous.nat b.locB) ?_ ?_⟩
    · exact fun x => (b.space.low x).2.trans (((h x).1.trans (h x).2.1).trans (h x).2.2.1)
    exact fun g => ⟨b.space.high g.1,g.2.2.2⟩

end BOne.Resolve
