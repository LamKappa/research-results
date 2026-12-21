import Word3.LinkWeight

/-! One complete trial level. It resets the raw count, carries out all
subcube scans and adds exactly the scaled level answer. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}
namespace Host
open Ram.Relocate

variable {P : X → Panel α b} {x : X} {B s z i j : ℕ}
    {D : Device} {m n : Store} {body : Ram.Code}

variable {hb : 0 < b.batches} {u : ℕ}

def controller (K : ℕ) (body : Ram.Code) :=
  Ram.Code.seq beginLevel (.seq (descend (callTrial K body)) endLevel)

def stageTime (work c : ℕ) := 885 + (565+32*c)*work

theorem stage_run (r : Runway P C x B s D z) (cap : Cap (P x) D.limit)
    (free : Independent C)
    (program : Counts (session C P) (choice hb P) body z)
    (hj : j ≤ (P x).len)
    (space : ∀ i < (P x).extent j, (((P x).atOrdinal hb hj i).leftTab (C.fence x)).stop ≤ s)
    (cost : u+(P x).amount hj*2^((P x).len-j) ≤ D.limit)
    (a : Regs (P x) B (j+1) u m) (ok : Safe D B m) (pos : point B s D C x m) :
    Achieves D (controller (C.fence x) body) m
      (stageTime ((P x).duration hj false) (fee (C.n x) z)) fun y =>
        Regs (P x) B j (u+(P x).amount hj*2^((P x).len-j)) y ∧
        Safe D B y ∧ quiet B s m y := by
  have := r.low
  have := r.top
  have := r.fence
  obtain ⟨y,t₁,h₁,c₁,base,level,size,clear,fy,ey⟩ := stage_start r cap hj a ok
  have ky : quiet B s m y := fun j hi h1 h2 => ey _ hi (by omega) (by omega) (by omega)
  have step (i : ℕ) (hi : 17 ≤ i) (ht : i ≤ 21) : y i=m i := ey _ (by omega) (by omega)
    (by omega) (by omega)
  have levelCap : (P x).amount hj ≤ D.limit :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=(P x).len-j) (by decide : 0<2))).trans
      ((Nat.le_add_left ..).trans cost)
  obtain ⟨w,t₂,h₂,c₂,ew,fw,count,_⟩ := for_counts r free program hj space (cap.rows _ hj)
    levelCap ⟨r.stable m y pos ky,base,level⟩ fy size
    ((step _ (by decide) (by decide)).trans a.one) clear
  have old (i : ℕ) (hi : 17 ≤ i) (ht : i ≤ 21) : w i=m i :=
    (ew.2 _ (by omega) (by omega) (.inl (by omega))).trans (step _ hi ht)
  have mid : Middle (P x) B j u w :=
    ⟨ew.1.trans base,(ew.2 _ (by decide) (by decide) (.inl (by omega))).trans level,
      (old _ (by decide) (by decide)).trans a.total,
      (old _ (by decide) (by decide)).trans a.prev.2,
      (old _ (by decide) (by decide)).trans a.one,
      (old _ (by decide) (by decide)).trans a.prev.1,
      (old _ (by decide) (by decide)).trans a.phases⟩
  obtain ⟨n,t₃,h₃,c₃,fin,fn',en⟩ := accumulate r cap hj mid fw count cost
  exact ⟨_,_,h₁.seq (h₂.seq h₃),by unfold levelTime at c₂;unfold stageTime;omega,
    fin,fn',(ky.trans ew.quiet).trans en⟩

end Host
end Word3.Probe.Link
