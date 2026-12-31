import BOne.MainInstalled

/-! Uniform required implementation for terminal calls. The data
must be recovered from live RAM slots at the indicated offsets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
namespace BOne.Main
open Word3 Word3.Ram Word3.Rank.Deploy
variable {κ p m k w N K : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}
  {D : Device} {s y : Store} {j : Turn T w N K}

def span (x : Setup.Data T w) := 4*unit x

theorem span_bound (h : Enter j D s) : Setup.ranks j.x + span j.x ≤ D.words :=
  (before_end j.x 4 (by decide)).trans h.room

structure Terminal (T : Setup.Rig κ p m k) (w U : ℕ) where
  body : Code
  K : ℕ
  e : ℕ
  eW : ℕ
  run : ∀ {D : Device} (x : Setup.Data T w) (q : Mask x) (m : Store) (f g : ℤ → ℤ),
    K ≤ x.n → (x.n+2)^eW ≤ D.limit → span x ≤ D.limit →
    (J x q).tmp ≤ unit x →
    (∀ i : Fin x.inst.a, (f (x.inst.A i)).natAbs ≤ (x.n+2)^U) →
    (∀ i : Fin x.inst.b, (g (x.inst.B i)).natAbs ≤ (x.n+2)^U) →
    Fixed x q m → Params x m →
    (∀ i : Fin x.inst.a, m (unit x+i.val) = f (x.inst.A i)) →
    (∀ i : Fin x.inst.b, m (unit x+x.inst.a+i.val) = g (x.inst.B i)) →
    D.input = x.inst.tape x.n → D.length = inputWords x.n → Ram.Fits D.limit m →
    (J x q).emitFixed D.input D.length (span x) D.limit body
      (charge x.n (cost x) e) K (launch x) (selected x q) f g m

theorem emitted (A : Terminal T w (U κ p w)) {a : Index T w N A.K} (r : Loaded a D s)
    (hw : ((data a).n+2)^A.eW ≤ D.limit) (hs : D.words ≤ D.limit) (hv : Ram.Fits D.limit s) :
    (J (data a) (carry a)).emitFixed D.input D.length (span (data a)) D.limit A.body
      (charge (data a).n (cost (data a)) A.e) A.K
      (launch (data a)) (selected (data a) (carry a)) (f a) (g a) (view (parent a) s) := by
  have ready := (stage_active r.live).good
  obtain ⟨W,reg⟩ := ready.result.reg
  have ports : Setup.Ports (data a) D s := ready.enter.live.1
  have sh : span (data a) ≤ D.limit :=
    (Nat.le_add_left _ _).trans ((span_bound ready.enter).trans hs)
  refine A.run (D:=D) (data a) (carry a) _ _ _ (parent a).1.small hw sh reg.boundary
    (fun i => left_bound (data a) (carry a) (scheduled a) _)
    (fun i => right_bound (data a) (carry a) (scheduled a) _)
    ready.result.fixed r.params ?_ ?_ ports.tape ports.length (fun i => hv (Setup.ranks (data a)+i))
  · intro i
    rw [view,Relocate.view,← Nat.add_assoc,pos]
    exact r.weights.left i
  · intro i
    rw [view,Relocate.view,← Nat.add_assoc,← Nat.add_assoc,pos]
    exact r.weights.right i

end BOne.Main
