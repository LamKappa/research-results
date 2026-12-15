import RealT4.Horner
import RealT4.ScaleMachine

/-! A single linear pass through weighted records. Every source and destination
address is a word. No multiplication of real registers occurs. -/
noncomputable section
namespace RealT4.Machine

abbrev Edge := ℕ × ℕ × ℤ
abbrev Limits := ℕ × ℕ
abbrev Net := (Limits × Config) × RealTree

def fanP : Code ((Config × RealTree) × Edge) (ℕ × ℝ) :=
  .bind (.seq (.gate (.pair (.pair (.fst (.fst L)) (.pair (.fst R) (.snd L)))
      (.snd (.fst L)))) Tree.fetchP)
    (.bind (.seq (.gate (.pair (.fst (.fst (.fst L)))
      (.pair (.snd (.snd (.snd L))) R))) scaleP)
      (.gate (.pair (.fst (.snd (.snd (.fst L)))) R)))

def edgeVal (V : ℕ → ℝ) (e : Edge) := (e.2.1,(e.2.2:ℝ) * V e.1)

structure Spec (M h : ℕ) : Prop where
  two : 2 ≤ M
  depth : h ≤ M
  full : M < 2^h

def Represents (M h : ℕ) (t : RealTree) (V : ℕ → ℝ) :=
  ∀ j ≤ M, Tree.fetch h j t 0 = V j

theorem fan_runs {M h : ℕ} (c : Spec M h) (t : RealTree) (V : ℕ → ℝ) (e : Edge)
    (hs : e.1 ≤ M) (hw : e.2.2.natAbs ≤ M) (hr : Tree.fetch h e.1 t 0 = V e.1) :
    Runs M fanP (((h,0),t),e) (edgeVal V e) (170+h*180) := by
  apply Runs.bind (y:=Tree.fetch h e.1 t 0) (a:=65+h*100) (b:=100+h*80)
  · apply Runs.seq (y:=((h,e.1,t),0)) (a:=24) (b:=40+h*100)
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · exact Tree.fetchP_runs t 0 c.two c.depth hs
    · omega
  · apply Runs.bind (y:=(e.2.2:ℝ)*Tree.fetch h e.1 t 0) (a:=85+h*80) (b:=12)
    · apply Runs.seq (y:=(h,e.2.2,Tree.fetch h e.1 t 0)) (a:=24) (b:=60+h*80)
      · exact .gate rfl (by simp [Gate.safe]) (by decide)
      · exact scaleP_runs _ c.depth c.two hw (hw.trans_lt c.full)
      · omega
    · refine .gate ?_ (by simp [Gate.safe]) (by decide)
      change (e.2.1,(e.2.2:ℝ)*Tree.fetch h e.1 t 0) = _
      rw [hr]; rfl
    · omega
  · omega

variable {X : Type} [Fmt X]

def scatter (g : Gate (Limits × X) Edge) :
    Code ((Config × Net) × List X) RealTree :=
  aggregate (.seq (.gate (.pair (.pair (.snd (.fst L)) (.snd L)) (.pair (.fst (.fst L)) R)))
    (.seq (.bind (.seq (.gate R) (.gate g)) (.gate (.pair (.fst L) R))) fanP))

def table (h : ℕ) (V : ℕ → ℝ) (edge : X → Edge) (xs : List X) : RealTree :=
  aggEnd (fun x => edgeVal V (edge x)) h xs .empty

structure EdgesValid (M : ℕ) (xs : List X) (e : X → Edge) : Prop where
  src : ∀ x ∈ xs, (e x).1 ≤ M
  dst : ∀ x ∈ xs, (e x).2.1 ≤ M
  weight : ∀ x ∈ xs, (e x).2.2.natAbs ≤ M

omit [Fmt X] in
theorem table_spec {h M : ℕ} (c : Spec M h)
    (V : ℕ → ℝ) {e : X → Edge} {xs : List X} (ok : EdgesValid M xs e) :
    Represents M h (table h V e xs) (sumTo (fun x => edgeVal V (e x)) xs) := by
  intro j hj
  apply aggregate_fetch xs _ (hj.trans_lt c.full)
  exact fun x hx => (ok.dst x hx).trans_lt c.full

def scatterCost (h m : ℕ) := 10+m*(480+h*440)

theorem scatter_runs {M h : ℕ} (c : Spec M h) (t : RealTree) (V : ℕ → ℝ)
    (g : Gate (Limits × X) Edge) (dims : Limits) (xs : List X)
    (e : X → Edge) (ok : EdgesValid M xs e)
    (hg : ∀ x ∈ xs, g.val (dims,x) = e x) (hs : ∀ x ∈ xs, g.safe M (dims,x))
    (ht : g.size ≤ 70) (hr : ∀ x ∈ xs, Tree.fetch h (e x).1 t 0 = V (e x).1) :
    Runs M (scatter g) (((h,0),((dims,(h,0)),t)),xs) (table h V e xs)
      (scatterCost h xs.length) := by
  let f := fun x => edgeVal V (e x)
  have cost : scatterCost h xs.length = 10 + xs.length * (290+h*180+190+h*260) := by
    unfold scatterCost; ring
  rw [cost]
  apply aggregate_runs (f:=f) xs c.two c.depth (fun x hx => ok.dst x hx)
  intro x hx
  apply Runs.seq (y:=(((h,0),t),dims,x)) (a:=24) (b:=260+h*180)
  · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
  · apply Runs.seq (y:=(((h,0),t), e x)) (a:=84) (b:=170+h*180)
    · apply Runs.bind (y:=e x) (a:=74) (b:=8)
      · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2))
          (.gate (hg x hx) (hs x hx) ht) (by omega)
      · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
      · omega
    · exact fan_runs c t V (e x) (ok.src x hx) (ok.weight x hx) (hr x hx)
    · omega
  · omega

end RealT4.Machine
