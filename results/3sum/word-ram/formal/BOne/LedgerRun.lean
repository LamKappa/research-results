import BOne.LedgerCode
import BOne.LedgerAll
import BOne.TrialTail

/-! One final matching sweep, including the reconstruction and
selected-word test for every surviving match. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)
variable {X Y : Type} {B : Context X} {G : Context Y} {π : Y → X} {s : X → ℕ}
    {D : (x : X) → Seven.Data p m (s x)} {P : (x : X) → Certificate.Dye p m (s x)}
    {d : (x : X) → ShiftWord p m J (s x)} {t : (x : X) → Tag p m (s x)}
variable {i : (x : X) → Fin (length T (d x) (t x))}
    {v : (x : X) → Seen T (d x) (t x)}
    {j : (x : X) → GridSite p m (s x)}

theorem read_matches (h : Readable B p m s D) (u : Marked B p m s P)
    (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (r : Installed T B s D P d t) (a : RRead T B s d t v) (z : Series B (N:=s) j) :
    Adds B (fun _ => 0) (fun x => Join.hits T (D x) (P x) (d x) (t x) (v x) (j x))
      (M:=fun x => Emitter.card p m (s x))
      (fun x => gathered T (D x) (P x) (d x) (t x) (v x) (j x)) := by
  have ord := query T (j:=j) h u r a z
  have d₀ : Series B d := a.map fun z => z.1.1
  have t₀ : Series B t := a.map fun z => z.1.2
  refine @Interval.Counts.emit X B (count T d t) (fun x => depth p m (s x))
    (fun x => Emitter.card p m (s x))
    (fun x => matchAt T (D x) (P x) (d x) (t x) (v x) (j x))
    (fun _ _ => Classical.propDecidable _)
    (fun x i => give T (D x) (d x) (t x) (v x) (j x) i) ord ?_
  intro Y G π e l hl _
  have g := lread T (i:=l) (h.length.pull e) (d₀.pull e) (t₀.pull e) hl
  exact post T (j:=fun y => j (π y)) (h.pull e) (gain.pull e) g (a.pull e) (z.pull e)

theorem execute (h : Readable B p m s D) (u : Marked B p m s P)
    (gain : Access B s (fun x => Names.gain T.g (b*s x))) :
    Executes T B s (fun x => Emitter.card p m (s x)) D P
      (fun x => emitTask T (D x) (P x)) := by
  refine ⟨h,u,h.length.capacity (arity p m),?_⟩
  intro Y G π e d t v j r a z
  exact read_matches T (j:=j) (h.pull e) (u.pull e) (gain.pull e) r a z

theorem emission (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (large : ∀ x, 100 ≤ level p m (s x))
    (h : Readable B p m s D) (u : Marked B p m s (fun x => T.maps (D x)))
    (gain : Access B s (fun x => Names.gain T.g (b*s x))) :
    Adds B (cells p m s) (testCost p m s)
      (M:=fun x => Emitter.card p m (s x)) (fun x => debt T (D x) (T.maps (D x))) := by
  have e := (execute T h u gain).run big hm hn gain
  refine (e.enlarge (fun _ => le_rfl) ?_).replace (fun x => aggregated T (D x) (T.maps (D x)))
  intro x
  refine bound T _ _ _ big hm (hn x) (large x) (probe_bound T big hm (hn x) _) ?_
  rw [expanded]
  exact (T.reads big hm (hn x) (D x)).2.2.1.trans
    ((Plan.budget_eq p m (s x) _).le.trans (Nat.pow_le_pow_right
      (Nat.pow_pos (by decide : 0 < 2)) (by decide : hitBits ≤ timeBits)))

end BOne.Join
