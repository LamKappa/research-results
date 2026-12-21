import Word3.BatchLoop
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
variable {Q : X → Task T w} {u : (x : X) → (Q x).Chunk}
variable {B : X → ℕ} {U : Panel.Engine T} {x : X} {D : Device} {s y z : Store}
variable {O : X → ℕ} {r : (x : X) → (Q x).Request}
namespace Board
abbrev Ticket (Q : X → Task T w) := Tour.Index (fun x => (Q x).batches)
def page (Q : X → Task T w) (j : Ticket Q) := Q j.1.1
def group (Q : X → Task T w) (j : Ticket Q) := (page Q j).group j.1.2
def position (O : X → ℕ) (j : Ticket Q) := O j.1.1
def base (Q : X → Task T w) (O : X → ℕ) (j : Ticket Q) := (page Q j).base (O j.1.1)

variable (b : Board C Q U O)
include b

theorem reader : Embeds b.process.stage C (fun j => j.1.1) :=
  b.process.inside (fun h => h.data)

theorem at_group : Group b.process.stage (page Q) (group Q) := by
  apply (b.toInterface.pull b.reader).decode
  exact (b.process.index b.toInterface.groups.word).change
    (fun j => ((page Q j).group_id j.1.2).symm)

theorem large (j : Ticket Q) : 9 ≤ base Q O j :=
  (b.positive _).trans (Nat.le_add_right ..)

theorem keep_slab {j : Ticket Q} (h : b.process.stage.ready j D s)
    (eq : ∀ i ≥ 9, i < base Q O j ∨ base Q O j + (page Q j).space U ≤ i → y i = s i) :
    b.process.stage.ready j D y := by
  rcases j with ⟨⟨x,k⟩,m⟩
  change ∀ i ≥ 9, i < (Q x).base (O x) ∨ (Q x).stop U (O x) ≤ i → y i = s i at eq
  have hh : Step C Q U O x D m (k.val+1) s := h.1
  have e : O x ≤ (Q x).base (O x) := Nat.le_add_right ..
  have keep (i : ℕ) (hi : 9 ≤ i) (p : i < O x ∨ (Q x).stop U (O x) ≤ i) : y i = s i :=
    eq i hi (p.imp_left fun t => t.trans_le e)
  obtain ⟨l,r,_⟩ := b.roomAt hh.data
  have hf := b.first
  exact ⟨⟨b.stable hh.data keep,fun i hi e p => (keep i hi p).trans (hh.frame i hi e p),
    (Q x).store_visible hh.written (fun i h t => eq i ((b.positive x).trans h) (.inl t))⟩,
    (eq _ hf (.inl (by omega))).trans h.2.1,
    (eq _ (Nat.le.step hf) (.inl (by omega))).trans h.2.2⟩

theorem bay : Bay b.process.stage (page Q) U (base Q O) := by
  have e := b.reader
  refine ⟨b.toInterface.pull e,(b.first.trans (Nat.le_add_right ..)),
    (e.nat b.site).add (e.nat b.room),?_,fun h en => b.keep_slab h en⟩
  intro j D s h
  obtain ⟨l,r,t⟩ := b.roomAt h.1.data
  exact ⟨b.first.trans ((Nat.le_add_right ..).trans l),r.trans (Nat.le_add_right ..),t⟩

def prepared (b : Board C Q U O) : Context (Ticket Q) where
  n := b.process.stage.n
  first := b.process.stage.first
  fence := b.process.stage.fence
  ready j D y := b.process.stage.ready j D y ∧ (page Q j).Slab U (group Q j) (base Q O j) y
  stable := by
    rintro j D y z ⟨h,k⟩ t
    have l := (b.bay.fits h).2.1
    exact ⟨b.process.stage.stable h t,fun a c q u =>
      (t _ (.inr (l.trans (Nat.le_add_right ..)))).trans (k a c q u)⟩

theorem seen : Embeds b.prepared b.process.stage id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.1⟩

theorem sink : Sink b.prepared (page Q) U (group Q) (position O) (base Q O) := by
  have m := b.seen
  have e := b.reader.chain m
  refine ⟨b.toInterface.pull e,b.at_group.pull m,e.nat b.site,m.nat b.bay.base,?_,fun h => h.2⟩
  intro j D y h
  have k := b.roomAt (e.ready h)
  have z := (b.bay.fits h.1).2.2
  exact ⟨k.2.1,le_rfl,(Nat.add_le_add_left (Nat.le_add_right ..) _).trans z⟩

end Board
end Word3.DenseJob
