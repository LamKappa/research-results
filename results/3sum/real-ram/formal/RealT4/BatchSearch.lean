import RealT4.Transition

noncomputable section
namespace RealT4.Circuit
open RealT4.Search RealT4.Machine
variable {I X A : Type} [Fmt X] [Fmt A] {C : Context I X} {n : I → ℕ} {l : I → List A}
  {ok : I → A → Prop} {test : I → A → ℕ → Bool}

/-- One whole-batch transition, including construction of the queries, the
adaptive batch itself, and zipping its flags back to their original requests. -/
def BatchTest.advance (b : BatchTest C n A ok test) (s : Extent C n)
    {xs : I → List (A × Cut)} (f : Batch C xs)
    (good : ∀ i, ∀ a ∈ xs i, ok i a.1) :
    Batch C (fun i => (xs i).map
      (fun y => (y.1,step (n i) (test i y.1) y.2))) := by
  let ask := fun i (x : A × Cut) => (x.1,probe (n i) x.2)
  let D := f.eval.items
  let x := D.use.right
  let bound := Eval.localAt (C:=C) s.count f
  let qs := f.map ask
    (x.left.both ((x.right.mid.add (D.const 1)).min bound))
  have hg : ∀ i, ∀ t ∈ (xs i).map (ask i), ok i t.1 ∧ t.2 ≤ n i := by
    intro i t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact ⟨good i p hp, Nat.min_le_right _ _⟩
  let ans := b.apply C id (fun _ => rfl) (fun _ => rfl) C.unit.use qs hg
  let pred := fun i (x : A × Cut) => test i x.1 (probe (n i) x.2)
  let flags := ans.change (zs:=fun i => (xs i).map (pred i))
    (fun _ => by rw [List.map_map];rfl)
  let res := f.attach pred flags (C.bool false)
  let u := res.eval.items.use.right
  let e := res.map (fun _ (a : (A × Cut) × Bool) => (a.1.1,Search.change a.1.2 a.2))
    (u.left.left.both (u.left.right.bisect u.right))
  exact e.change (fun i => by rw [List.map_map];rfl)

def BatchTest.pull {J Y : Type} [Fmt Y] (b : BatchTest C n A ok test)
    (D : Context J Y) (p : J → I) (he : ∀ j, D.level j=C.level (p j))
    (hv : ∀ j, D.vol j=C.vol (p j))
    (env : Eval D.unit (fun j => C.data (p j))) :
    BatchTest D (fun j => n (p j)) A (fun j => ok (p j)) (fun j => test (p j)) where
  apply := by
    intro J' E inst Ectx q level vol r xs qs good
    let inD := Eval.unitUse (C:=D) env Ectx.unit q level r
    exact b.apply Ectx (p ∘ q) (fun j => (level j).trans (he _))
      (fun j => (vol j).trans (hv _)) inD qs good

def BatchTest.loop (b : BatchTest C n A ok test) (s : Extent C n)
    (f : Batch C l) (good : ∀ i, ∀ a ∈ l i, ok i a) :
    Eval C (fun i => searchState n l test i (s.width.n i)) := by
  let d := Eval.free (C:=C) s.width.get
  let u := stateBound s f test
  let D := d.rounds u C.vol
  let start := f.map (fun i a => (a,(0,n i)))
    (f.eval.items.use.right.both ((f.eval.items.const 0).both (Eval.localAt (C:=C) s.count f)))
  refine d.repeatAll _ u start.eval s.width.small ?_
  let p := fun j : Turns s.width.n => j.val.1
  let env := D.unit.use.left
  let b' := b.pull D p (fun _ => rfl) (fun _ => rfl) env
  let s' := s.pull D p (fun _ => rfl) env
  let cur : Batch D (fun j => searchState n l test j.val.1 j.val.2) :=
    ⟨D.use.right.right,⟨f.cost.k,fun j =>
      (List.length_map _).le.trans (f.cost.le j.val.1)⟩⟩
  have hg : ∀ j : Turns s.width.n, ∀ a ∈ searchState n l test j.val.1 j.val.2, ok (p j) a.1 := by
    intro j a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact good _ x hx
  let later := b'.advance s' cur hg
  exact later.eval.change (fun j => by unfold searchState; rw [List.map_map];rfl)

def BatchTest.seek (b : BatchTest C n A ok test) (s : Extent C n) (f : Batch C l)
    (good : ∀ i, ∀ a ∈ l i, ok i a) :
    Batch C (fun i => (l i).map (fun a => Search.seek (s.width.n i) (n i) (test i a))) := by
  let y := b.loop s f good
  let r := y.map (f.cost.down (by simp [searchState])) (fun _ z => z.2.1)
    y.items.use.right.right.left
  exact ⟨r.change (fun i => by unfold searchState; rw [List.map_map];rfl),
    f.cost.down (fun _ => (List.length_map _).le)⟩

end RealT4.Circuit
