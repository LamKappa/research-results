import RealT4.MemoryMachine
import RealT4.Lane

noncomputable section
namespace RealT4.Machine
open RealT4.Machine.Tree

/-- A distinguished known-zero register and an address width. -/
abbrev Config := ℕ × ℝ
abbrev Access := (Config × Tree ℝ) × (ℕ × ℝ)

def addP : Code Access (Tree ℝ) :=
  let t : Gate Access (Tree ℝ) := .snd L
  let loc : Gate Access (Loc ℝ) := .pair (.fst (.fst L)) (.pair (.fst R) t)
  .bind (.seq (.gate (.pair loc (.snd (.fst L)))) fetchP)
    (.seq (.gate (.pair (.pair (.fst (.fst (.fst L))) (.pair (.fst (.snd L)) (.snd (.fst L))))
                  (.add R (.snd (.snd L))))) writeP)

theorem addP_runs {M h j : ℕ} (t : Tree ℝ) (x : ℝ)
    (h₂ : 2 ≤ M) (hh : h ≤ M) (hj : j ≤ M) :
    Runs M addP (((h,0),t),j,x) (write h j (fetch h j t 0 + x) t) (150+h*260) := by
  apply Runs.bind (y:=fetch h j t 0) (a:=60+h*100) (b:=85+h*160)
  · apply Runs.seq (y:=((h,j,t),0)) (a:=19) (b:=40+h*100)
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · exact fetchP_runs t 0 h₂ hh hj
    · omega
  · apply Runs.seq (y:=((h,j,t),fetch h j t 0+x)) (a:=34) (b:=50+h*160)
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · exact writeP_runs t _ h₂ hh hj
    · omega
  · omega

variable {E X : Type} [Fmt E] [Fmt X]

def aggStep (emit : Code (E × X) (ℕ × ℝ)) :
    Code ((Config × E) × X × Tree ℝ) (Tree ℝ) :=
  .bind (.seq (.gate (.pair (.snd L) (.fst R))) emit)
    (.seq (.gate (.pair (.pair (.fst (.fst L)) (.snd (.snd L))) R)) addP)

def aggregate (emit : Code (E × X) (ℕ × ℝ)) :
    Code ((Config × E) × List X) (Tree ℝ) :=
  .seq (.gate (.pair L (.pair R .empty))) (.scan (aggStep emit))

def sumTo (f : X → ℕ × ℝ) (xs : List X) (j : ℕ) : ℝ :=
  total xs (fun x => if (f x).1=j then (f x).2 else 0)

def aggEnd (f : X → ℕ × ℝ) (h : ℕ) (xs : List X) (t : Tree ℝ) :=
  xs.foldl (fun t x => write h (f x).1 (fetch h (f x).1 t 0 + (f x).2) t) t

omit [Fmt X] in
theorem agg_spec (f : X → ℕ × ℝ) {h : ℕ} (xs : List X) (t : Tree ℝ)
    (hkeys : ∀ x ∈ xs, (f x).1 < 2^h) {j : ℕ} (hj : j < 2^h) :
    fetch h j (aggEnd f h xs t) 0 = fetch h j t 0 + sumTo f xs j := by
  induction xs generalizing t with
  | nil => simp [aggEnd,sumTo]
  | cons x xs ih =>
    have h₀ := hkeys x (by simp)
    have h₁ : ∀ y ∈ xs, (f y).1 < 2^h := fun y hy => hkeys y (by simp [hy])
    change fetch h j (aggEnd f h xs (write h (f x).1 (fetch h (f x).1 t 0 + (f x).2) t)) 0 = _
    rw [ih _ h₁,fetch_write hj h₀]
    unfold sumTo
    rw [total_cons]
    by_cases he : j=(f x).1 <;> simp [he,Ne.symm,add_assoc]

variable {M h B : ℕ} {e : E} {p : Code (E × X) (ℕ × ℝ)} {f : X → ℕ × ℝ}

theorem agg_loop (xs : List X) (t : Tree ℝ) (h₂ : 2 ≤ M) (hh : h ≤ M)
    (keys : ∀ x ∈ xs, (f x).1 ≤ M)
    (runEmit : ∀ x ∈ xs, Runs M p (e,x) (f x) B) :
    Runs M (.scan (aggStep p)) (((h,0),e),xs,t) (aggEnd f h xs t)
      (1+xs.length*(B+190+h*260)) := by
  induction xs generalizing t with
  | nil => exact .scanNil (by simp)
  | cons x xs ih =>
    let s := write h (f x).1 (fetch h (f x).1 t 0+(f x).2) t
    have hrest := ih s (fun y hy => keys y (by simp [hy])) (fun y hy => runEmit y (by simp [hy]))
    refine Runs.scanCons (z:=s) (b:=B+185+h*260) ?_ hrest ?_
    · apply Runs.bind (y:=f x) (a:=B+9) (b:=170+h*260)
      · exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 8))
          (runEmit x (by simp)) (by omega)
      · exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 19))
          (addP_runs t (f x).2 h₂ hh (keys x (by simp))) (by omega)
      · omega
    · rw [List.length_cons, Nat.succ_mul]; omega

theorem aggregate_runs (xs : List X) (h₂ : 2 ≤ M) (hh : h ≤ M)
    (keys : ∀ x ∈ xs, (f x).1 ≤ M)
    (runEmit : ∀ x ∈ xs, Runs M p (e,x) (f x) B) :
    Runs M (aggregate p) (((h,0),e),xs) (aggEnd f h xs .empty)
      (10+xs.length*(B+190+h*260)) := by
  exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 8))
    (agg_loop xs .empty h₂ hh keys runEmit) (by omega)

omit [Fmt X] in
theorem aggregate_fetch (xs : List X) (keys : ∀ x ∈ xs, (f x).1 < 2^h)
    {j : ℕ} (hj : j < 2^h) :
    fetch h j (aggEnd f h xs .empty) 0 = sumTo f xs j := by
  rw [agg_spec _ _ _ keys hj,fetch_empty,zero_add]

end RealT4.Machine
