import Candidate.Offline2087.RSeries
import Candidate.Offline2087.Evidence

/-! Direct statement with real service instants and arbitrary travel or
waiting between them. The proved lower bound on the comparator's next
service is the only geometric restriction used. -/
namespace Offline2087.Time
open OnlineRTSP Completion

variable {n : Nat} {d : Data n} {r : Calendar n}
inductive Run (d : Data n) (r : Calendar n) :
    Site n → R → List (Fin n) → R → Prop
  | home {x t e} (travel : t+embed (d.dist x none)≤e) : Run d r x t [] e
  | serves {x t i b l e} (travel : t+embed (d.dist x (some i))≤b)
      (openAt : embed (r i)≤b)
      (rest : Run d r (some i) (b+embed (d.work i)) l e) :
      Run d r x t (i::l) e

def FeasibleTime (d : Data n) (r : Calendar n) (e : R) :=
  ∃ l, Full l ∧ Run d r none (embed 0) l e

theorem embed_add (x y : Rat) : embed (x+y)=embed x+embed y := rfl
theorem embed_mul (x y : Rat) : embed (x*y)=embed x*embed y := rfl

theorem run_finish (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) (l : List (Fin n)) :
    Run d r x (embed t) l (embed (finish d r x t l)) := by
  induction l generalizing x t with
  | nil => exact .home (Completion.le_refl _)
  | cons i l ih =>
    let b := max (t+d.dist x (some i)) (r i)
    apply Run.serves (b:=embed b)
    · rw [←embed_add,reflects];unfold b;grind
    · rw [reflects];unfold b;grind
    · exact ih _ (b+d.work i)

theorem against_run {x : Site n} {t e : R} {l : List (Fin n)}
    (a : Run d r x t l e) {b : Rat} (p : embed b≤t) :
    embed (finish d r x b l)≤e := by
  induction a generalizing b with
  | home z => exact le_trans (real_add p (Completion.le_refl _)) z
  | @serves x t i s l e u v _ ih =>
    rw [finish]
    apply ih
    rw [embed_add]
    apply real_add _ (Completion.le_refl _)
    rw [Rat.max_def]
    split
    · exact v
    · exact le_trans (real_add p (Completion.le_refl _)) u

theorem attained (d : Data n) (r : Calendar n) :
    FeasibleTime d r (embed (OPT d r)) ∧
    ∀ e, FeasibleTime d r e → embed (OPT d r)≤e := by
  refine ⟨⟨_,optimum_full d r,run_finish ..⟩,?_⟩
  rintro e ⟨l,p,v⟩
  exact le_trans ((reflects ..).mpr (OPT_le_order d r p))
    (against_run v (Completion.le_refl _))

theorem nonnegative_scale (q : Rat) (k : 0≤q) {u v : R} (h : u≤v) :
    embed q*u ≤ embed q*v := by
  obtain ⟨x,rfl⟩ := represent u
  obtain ⟨y,rfl⟩ := represent v
  have z := (follows x).maximum (follows y)
  rw [max_right h] at z
  apply ((fixed q).mul (follows x)).le ((fixed q).mul z)
  intro n
  exact Rat.mul_le_mul_of_nonneg_left (by grind) k

/-- Strengthening the comparison to real service instants leaves both
the original minimum and the bit machine unchanged. -/
theorem unrestricted {f : Algorithm} (proof : Certifies f) :
    ∃ (m : Machine) (p : Poly), ∀ i : Case, ∃ t,
      m.Sends i.payload t (tapeOut f i) ∧ t≤p.atN i.total ∧
      Trace i.inp.d i.inp.r none 0 (f i) (readTape (tapeOut f i))
        (result f i).actions (result f i).endTime ∧
      Valid i.inp (result f i) ∧
      Run i.inp.d i.inp.r none (embed 0) (f i) (embed (result f i).endTime) ∧
      FeasibleTime i.inp.d i.inp.r (embed (optimum i.inp)) ∧
      (∀ e, FeasibleTime i.inp.d i.inp.r e →
        embed (optimum i.inp)≤e ∧
        embed (result f i).endTime≤embed (16695661739/8000000000)*e) := by
  obtain ⟨m,p,v⟩ := proof
  refine ⟨m,p,fun i => ?_⟩
  obtain ⟨t,e,b,s,a,c,_⟩ := v i
  obtain ⟨u,r⟩ := attained i.inp.d i.inp.r
  refine ⟨t,e,b,s,a,run_finish ..,u,fun endAt f₀ => ⟨r _ f₀,?_⟩⟩
  have first := (reflects ..).mpr c
  rw [embed_mul] at first
  exact le_trans first (nonnegative_scale factor (by decide +kernel) (r endAt f₀))

theorem real_output :
    ∀ (i : Case) (e : R), FeasibleTime i.inp.d i.inp.r e →
      embed (result threeWindows i).endTime ≤ embed (16695661739/8000000000)*e := by
  obtain ⟨_,_,h⟩ := unrestricted threeWindows_spec
  intro i e t
  obtain ⟨_,_,_,_,_,_,_,u⟩ := h i
  exact (u e t).2
end Offline2087.Time
