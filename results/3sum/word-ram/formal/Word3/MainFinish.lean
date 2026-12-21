import Word3.MainTour

/-! Consume the completed archive in the same machine run. The result
is stated on all original target positions in the final store. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}

def finalBoard (T : Routes.Kit κ p m k) (w N K : ℕ) : Context (Input T w N K) where
  n u := u.x.n
  first := 18
  fence u := Setup.front u.x
  ready u := (Resolve.terminal (fun x => ptr x 9)).ready u.x
  stable := fun h e => (Resolve.terminal (fun x : Prepare.Data T w => ptr x 9)).stable h e

theorem finalBack (T : Routes.Kit κ p m k) (w N K : ℕ) :
    Embeds (finalBoard T w N K) (Resolve.terminal (fun x => ptr x 9)) Input.x :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h⟩

def expense (u : Input T w N K) := allCost u + cost u.x

attribute [local irreducible] per cost

theorem finish (P : Picker T w) (hn : P.N ≤ N)
    (A : Probe.Link.Launch.Terminal T w (U κ p w)) :
    Does (board T w N A.K) expense (fun u _ _ y => u.x.inst.Answers y) := by
  have last := (Resolve.Turn.final T w).extend (finalBack T w N A.K)
  unfold expense
  refine (sweep P hn A).seq last (fun _ => rfl) (fun _ => rfl) ?_ (fun _ _ h => h)
  intro u D s y _ h
  exact Resolve.Turn.terminal_ready h.init.live.1 h.init.room h.bank

structure Program (T : Routes.Kit κ p m k) (w : ℕ) where
  N : ℕ
  K : ℕ
  code : Code
  stop : ℕ
  degree : ℕ
  clock : ℕ
  run : ∀ {u D s}, Init (board T w N K) u D s stop degree →
    ∃ y t, Run D.input D.length D.words D.limit code s y t ∧
      t ≤ charge u.x.n (expense u) clock ∧ u.x.inst.Answers y

theorem program (T : Routes.Kit κ p m k) (w : ℕ) : Nonempty (Program T w) := by
  obtain ⟨P⟩ := picker T w
  obtain ⟨A⟩ := Probe.Link.Launch.terminal T w (U κ p w)
  obtain ⟨c,s,d,e,r⟩ := finish P le_rfl A
  exact ⟨P.N,A.K,c,s,d,e,r⟩

end Word3.Main
