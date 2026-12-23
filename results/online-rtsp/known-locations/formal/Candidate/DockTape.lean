import Candidate.SmallCase
import Candidate.DReserve
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

omit fv in
structure ReadDock (N : I→Nat) (s : I→Expr) (m : ∀ i, Dock (V i)) (r : ∀ i, V i→Rat) (L : Nat) : Prop where
  fixed : ∀ i,(m i).J=L
  valid : ∀ i,∃ C,(m i).Licensed (r i) C
  raw : Ground N s (fun i => (m i).d) (fun i => (m i).pool) (fun i => (m i).seeds)
  early : Scan N s (fun i => (m i).seeds) (fun i => (m i).early)
  late : Scan N s (fun i => (m i).seeds) (fun i => (m i).late)
  root : Calc N s (fun i => (m i).o)
  time : Ready N s (fun i => (m i).time)
  done : Calc N s (fun i => (m i).done)
  left : Apply N s (fun i => (m i).left)
  cell : Listed N s (fun i => (m i).launch.cell)
  launch : Clocked N s (fun i => (m i).launch)
  loop : Calc N s (fun i => (m i).loop)
  choice : Calc N s (fun i => (m i).choice)
  delay : Ready N s (fun i => (m i).delay)
  days : Apply N s r

omit fv in
theorem ReadDock.pull (h : ReadDock N s m r L) (p : J→I) {z : J→Expr}
    (ctx : Ready (fun j => N (p j)) z (fun j => s (p j))) :
    ReadDock (fun j => N (p j)) z (fun j => m (p j)) (fun j => r (p j)) L :=
  ⟨fun _ => h.fixed _,fun _ => h.valid _,h.raw.pull p ctx,h.early.pull p ctx,h.late.pull p ctx,
   h.root.pull p ctx,h.time.pull p ctx,h.done.pull p ctx,h.left.pull p ctx,h.cell.pull p ctx,
   h.launch.pull p ctx,h.loop.pull p ctx,h.choice.pull p ctx,h.delay.pull p ctx,h.days.pull p ctx⟩

omit fv in
theorem ReadDock.pre (h : ReadDock N s m r L) (p : J→I) :
    ReadDock (fun j => N (p j)) (fun j => s (p j)) (fun j => m (p j)) (fun j => r (p j)) L :=
  h.pull p (PT.id (h.time.input.reindex p))

theorem ReadDock.active (h : ReadDock N s m r L) : Calc N s (fun i => (m i).X) := by
  have f : Apply N s (fun i => Geo.project (m i).d (m i).seeds (m i).late (m i).o) :=
    fun ⦃_ _⦄ p _ ctx v => (h.raw.pull p ctx).project (h.late.pull p ctx) (h.root.pull p ctx) v
  exact h.raw.vertices.data.survivors h.root f h.done

omit fv in
theorem ReadDock.rho (h : ReadDock N s m r L) :
    ∀ i,Geo.Geometry (m i).d (m i).pool (m i).o (m i).seeds (m i).early (m i).late
      (2*Geo.sparseFactor L) := by
  intro i;obtain ⟨_,k⟩ := h.valid i
  rw [←h.fixed i];exact k.metric

end OnlineRTSP.Bit

