import Word3.BatchItems

/-! Decode a request, reconstruct the first provider, and compute both
the physical read address and the relative target offset. -/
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

theorem Group.number (g : Group C Q u) (h : Interface C Q) :
    NatFast C (fun x => (Q x).gid (u x)) := by
  have a := g.direct.label h.src.d
  have b := g.origin.label h.src.d
  have i := g.ids.pack h.src.a (Link.positive_batches T.valid) (Equiv.refl _)
  have s := g.back.label h.suffix
  have m := h.src.a.capacity T.block.batches
  have w := (h.src.d.capacity 2).mul m
  exact s.add ((h.suffix.capacity 2).mul ((i.add (m.mul b)).add (w.mul a)))

variable {r : (x : X) → (Q x).Request}

structure Scan (C : Context X) (Q : X → Task T w) (r : (x : X) → (Q x).Request) : Prop where
  i : NatFast C (fun x => (r x).1.val)
  f : Series C (N:=fun x => (Q x).l) (fun x => (r x).2)

def whereFor (Q : X → Task T w) (u : (x : X) → (Q x).Chunk)
    (r : (x : X) → (Q x).Request) (x : X) :=
  (Q x).location ((Q x).c (r x).1.val) (u x).1.1 (r x).2

def ownerFor (Q : X → Task T w) (u : (x : X) → (Q x).Chunk)
    (r : (x : X) → (Q x).Request) (x : X) :=
  (Q x).owner ((Q x).c (r x).1.val) (u x).1.1 (r x).2

variable (h : Interface C Q) (g : Group C Q u) (q : Scan C Q r)
include h g q

theorem write_at : NatFast C (whereFor Q u r) :=
  h.pay.locate C.self _ q.i (fun x => (r x).1.isLt) _ g.direct _ q.f

omit g in
theorem target_fields :
    Link.FieldReads C (p:=p) (k:=25*m) (a:=fun x => (Q x).l)
      (d:=fun x => (Q x).d) (v:=fun x => (Q x).e)
      (fun x => (Q x).data.z ((Q x).c (r x).1.val)) :=
  h.src.target.get C.self _ q.i (fun x => (r x).1.isLt)

omit g in
theorem reference :
    Series C (N:=fun x => (Q x).l)
      (fun x => (Q x).query ((Q x).c (r x).1.val) (r x).2) := by
  have z := target_fields h q
  exact ((z.hi.pair z.mid).pair q.f).map
    (fun a => ((a.1.2).1,((a.1.1).1,(a.1.1).2,(a.1.2).2),a.2-a.1.1))

theorem name :
    Series C (N:=fun x => (Q x).W)
      (fun x =>
        let v := ((Q x).data.z ((Q x).c (r x).1.val)).1.1
        nameOf (v+v-(u x).1.1)) := by
  have z := (target_fields h q).direct
  exact digit_name (Link.minus_series (Link.plus_series z z) g.direct)

theorem owner_id : NatFast C (fun x => (Q x).gid (ownerFor Q u r x)) := by
  have z := (target_fields h q).direct
  have a := Link.minus_series (Link.plus_series z z) g.direct
  have orig := digit_origin a
  have tag := (reference h q).map (fun a => (T.route.select a).1)
  have b := high (l:=fun x => (Q x).W) (j:=fun x => (Q x).j) (fun _ => Task.level _)
    (name h g q) h.merge.read
  exact Group.number (u:=ownerFor Q u r) ⟨g.direct,orig,tag,b⟩ h

theorem read_at (U : Panel.Engine T) :
    NatFast C (fun x => (Q x).fetch U (u x) ((Q x).c (r x).1.val) (r x).2) := by
  have z := target_fields h q
  have m₀ := (reference h q).map (fun a => (T.route.select a).2)
  have t := low (l:=fun x => (Q x).W) (j:=fun x => (Q x).j)
    (fun _ => Task.level _) (name h g q)
  have s := g.shifted h t
  have a := Link.plus_series (m₀.map (Orbit.label T.block)) s
  exact Panel.last_address U.alpha h.depth h.src.v (m₀.map (headOf p T.block))
    (m₀.map (serial T.serial)) a z.tail

end Word3.DenseJob
