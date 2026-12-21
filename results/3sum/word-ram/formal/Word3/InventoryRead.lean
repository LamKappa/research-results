import Word3.Inventory
noncomputable section
set_option autoImplicit false
namespace Word3.Source
open Ram Carry Grouped Trie Trie.Model
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ h : ℕ} {N B s : X → ℕ} {v f : (x : X) → Fin (N x) → ℤ}
theorem Column.pull (u : Column C κ v) (e : Embeds E C π) :
    Column E κ (N:=N ∘ π) (fun y => v (π y)) := by
  refine ⟨(e.nat u.scale).change (fun y => (e.n y).symm),e.nat u.count,
    fun y => (u.short _).trans_eq (e.n y).symm,?_,?_⟩
  · exact fun i a hi => u.item (e.chain i) a hi
  · intro y j; rw [e.n];exact u.bound _ _

theorem First.pull (d : First C κ v B) (e : Embeds E C π) :
    First E κ (N:=N ∘ π) (fun y => v (π y)) (B ∘ π) := by
  refine ⟨d.col.pull e,e.nat d.base,?_⟩
  intro y dev t h
  have q := d.seats (e.ready h)
  simp only [Function.comp_apply,indexValue,codes,e.n,e.fence]
  exact q

theorem Sums.pull (d : Sums C κ v f B) (e : Embeds E C π) :
    Sums E κ (N:=N ∘ π) (fun y => v (π y)) (fun y => f (π y)) (B ∘ π) := by
  refine ⟨d.col.pull e,e.nat d.base,?_⟩
  intro y dev t h
  have q := d.seats (e.ready h)
  simp only [Function.comp_apply,sumValue,codes,e.n,e.fence]
  exact q

end Word3.Source
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Setup
open Ram Source Trie Trie.Model Probe.Axes Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
variable (T : Routes.Kit κ p m k) (w : ℕ)

theorem firstA : First (memory T w) κ (N:=fun x => x.inst.a) A (table 0) :=
  ⟨(colA T w).pull (opened T w),(opened T w).nat (table_read T w 0),active T w 0⟩

theorem firstB : First (memory T w) κ (N:=fun x => x.inst.b) B (table 1) :=
  ⟨(colB T w).pull (opened T w),(opened T w).nat (table_read T w 1),active T w 1⟩

theorem firstC : First (memory T w) κ (N:=fun x => x.inst.c) C (table 2) :=
  ⟨(colC T w).pull (opened T w),(opened T w).nat (table_read T w 2),active T w 2⟩

theorem countA : Sums (memory T w) κ (N:=fun x => x.inst.a) A onesA (table 3) :=
  ⟨(colA T w).pull (opened T w),(opened T w).nat (table_read T w 3),active T w 3⟩

theorem countB : Sums (memory T w) κ (N:=fun x => x.inst.b) B onesB (table 4) :=
  ⟨(colB T w).pull (opened T w),(opened T w).nat (table_read T w 4),active T w 4⟩

theorem weightA : Sums (memory T w) κ (N:=fun x => x.inst.a) A fa (table 5) :=
  ⟨(colA T w).pull (opened T w),(opened T w).nat (table_read T w 5),active T w 5⟩

theorem weightB : Sums (memory T w) κ (N:=fun x => x.inst.b) B gb (table 6) :=
  ⟨(colB T w).pull (opened T w),(opened T w).nat (table_read T w 6),active T w 6⟩

end Word3.Setup
