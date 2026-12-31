import BOne.MainHeaders

/- Adapted from Word3/MainInstalled.lean in W1 for the B1 integer design. -/

/-! At invocation, the local register view contains both complete
weight arrays and the three exact pointers for this monomial. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 460000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable {j : Turn T w N K}
variable {a : Index T w N K}

theorem field_index {t : Stamp (Index T w N K)} (a : Index T w N K)
    (h : t ∈ fields T w N K) :
    ∃ i, spareSlot i ∧ t.place a = Setup.ranks (data a)+i := by
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨header1,.inl rfl,rfl⟩
  · exact ⟨header2,.inr (.inl rfl),rfl⟩
  · exact ⟨header3,.inr (.inr rfl),rfl⟩

def refreshed (a : Index T w N K) (D : Device) (s y : Store) :=
  Stamp.Put (stage T w N K) (fields T w N K) a D s y

theorem refreshed.params (r : refreshed a D s y) : Params (data a) (view (parent a) y) := by
  constructor
  · exact r.cells (field header1 (fun _ => 2)) (by unfold fields;exact List.mem_cons_self)
  · exact r.cells (field header2 (fun a => unit (data a)))
      (by unfold fields;apply List.mem_cons_of_mem;exact List.mem_cons_self)
  · exact r.cells (field header3 (fun a => launch (data a)))
      (by unfold fields;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;exact List.mem_cons_self)

theorem refreshed.guard (r : refreshed a D s y) : Shield (parent a) s y := by
  intro i hi
  apply r.frame i (hi.imp_right And.left)
  intro t ht
  obtain ⟨b,hb,h⟩ := field_index a ht
  rw [h]
  exact no_clash r.ready hb hi

theorem refreshed.high (r : refreshed a D s y) : ∀ i ≥ leftAt a, y i = s i := by
  intro i hi
  apply r.frame i (.inr ((front_weight (parent a)).trans hi))
  intro t ht
  obtain ⟨b,hb,h⟩ := field_index a ht
  rw [h]
  exact (lt_of_lt_of_le (slot_low r.ready hb) hi).ne'

theorem Weights.move (r : Weights a s) (h : ∀ i ≥ leftAt a, y i = s i) :
    Weights a y :=
  ⟨fun i => (h _ (Nat.le_add_right ..)).trans (r.left i),
   fun i => (h _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).trans (r.right i)⟩

structure Loaded (a : Index T w N K) (D : Device) (s : Store) : Prop where
  live : (stage T w N K).ready a D s
  weights : Weights a s
  params : Params (data a) (view (parent a) s)

theorem Loaded.stable (r : Loaded a D s) (e : Keep s y 22 (Setup.front (data a))) :
    Loaded a D y := by
  have eq : view (parent a) y = view (parent a) s :=
    funext fun i => e _ (.inr ((front (data a)).trans (Nat.le_add_right ..)))
  refine ⟨(stage T w N K).stable r.live e,r.weights.move
    (fun i hi => e i (.inr ((front_weight (parent a)).trans hi))),?_⟩
  rw [eq];exact r.params

def loaded (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) : Context (Index T w N K) where
  n a := (data a).n
  first := 22
  fence a := Setup.front (data a)
  ready := Loaded
  stable := Loaded.stable

def Installed : Goal (Index T w N K) :=
  fun a D s y => Loaded a D y ∧ Shield (parent a) s y

theorem install (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Does (stage T w N K) (fun a => lsize a+rsize a+0) Installed := by
  have stamp := Stamp.run (fields_ready T w N K) (distinct T w N K)
  refine (fill T w N K).seq stamp (fun _ => rfl) (fun _ => rfl) (fun _ r => r.1) ?_
  intro a D s u y _ v h
  have e : refreshed a D u y := h
  exact ⟨⟨h.ready,v.2.2.move e.high,e.params⟩,v.2.1.trans e.guard⟩

end BOne.Main
