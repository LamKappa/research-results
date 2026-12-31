import BOne.PaintJobs
import Word3.AnswerVector

/-! Read witnesses from the same four words that the three-list program
writes. The count guard is independent of signed cancellations. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace BOne.Single
open Word3
variable {n κ w : ℕ} (x : Single) (runs : Job n → Ram.Store)

def accepts (k : x.Pos) (u : Job n) :=
  decide (usable u k ∧ runs u (4*k.val) ≠ 0)

def takePair (k : x.Pos) : ℤ × ℤ :=
  match (jobs n).find? (x.accepts runs k) with
  | some u => (runs u (4*k.val+2),runs u (4*k.val+3))
  | none => (0,0)

theorem hit (hr : ∀ u, (x.paint u).Rows (runs u))
    (k : x.Pos) (u : Job n) (ha : x.accepts runs k u) :
    ∃ i j, (i,j) ∈ x.triples k ∧
      runs u (4*k.val+2) = (i.val:ℤ)+1 ∧ runs u (4*k.val+3) = (j.val:ℤ)+1 := by
  obtain ⟨⟨hu,hi,hj⟩,hn⟩ := of_decide_eq_true ha
  obtain ⟨i,j,he,a,b⟩ := (hr u k).2.2.2.2 hn
  obtain ⟨hz,hl,ht⟩ := (x.masked u i j k).mp he
  refine ⟨i,j,(x.mem_triples k i j).mpr ⟨hz,?_,?_,?_⟩,a,b⟩
  · intro h
    exact hu (hl.symm.trans ((congrArg (tone u.1) h).trans ht))
  · exact fun h => hi ((congrArg (tone u.1) h.symm).trans hl)
  · exact fun h => hj ((congrArg (tone u.1) h.symm).trans ht)

theorem missed (hr : ∀ u, (x.paint u).Rows (runs u)) (hl : x.len ≤ n)
    (k : x.Pos) (h : (jobs n).find? (x.accepts runs k) = none) : x.triples k = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨i,j⟩ he
  obtain ⟨hz,hij,hik,hjk⟩ := (x.mem_triples k i j).mp he
  obtain ⟨u,hu,hi,hj⟩ := separate hl hij hik hjk
  apply List.find?_eq_none.mp h u (each_job u)
  apply decide_eq_true
  exact ⟨hu,fun h0 => ((hr u k).2.2.1.mp h0) ⟨i,j,(x.masked u i j k).mpr ⟨hz,hi,hj⟩⟩⟩

theorem retrieved (hr : ∀ u, (x.paint u).Rows (runs u)) (hl : x.len ≤ n)
    (k : x.Pos) :
    if x.triples k = [] then x.takePair runs k = (0,0)
    else ∃ i j, (i,j) ∈ x.triples k ∧ (x.takePair runs k).1 = (i.val:ℤ)+1 ∧
      (x.takePair runs k).2 = (j.val:ℤ)+1 := by
  unfold takePair
  cases e : (jobs n).find? (x.accepts runs k) with
  | none => rw [ite_eq_left (x.missed runs hr hl k e)]
  | some u =>
    obtain ⟨i,j,hm,a,b⟩ := x.hit runs hr k u (List.find?_some e)
    rw [ite_eq_right (by intro h;rw [h] at hm;exact List.not_mem_nil hm)]
    exact ⟨i,j,hm,a,b⟩

def reduced (base : Ram.Store) (k : x.Pos) : Select.Row :=
  ⟨x.correction k (fun _ => 1) (fun _ => 1) (base (4*k.val)),
    x.correction k x.f x.g (base (4*k.val+1)),(x.takePair runs k).1,(x.takePair runs k).2⟩

def store (base : Ram.Store) := AnswerVector.serialize x.input (x.reduced runs base)

theorem readback (hr : ∀ u, (x.paint u).Rows (runs u))
    (hl : x.len ≤ n) {base : Ram.Store} (hb : x.input.Rows base) :
    x.answers (x.store runs base) := by
  intro k
  obtain ⟨a,b,c,d⟩ := AnswerVector.serialized x.input (x.reduced runs base) k
  obtain ⟨u,v⟩ := x.corrected k hb
  unfold store
  rw [a,b,c,d]
  refine ⟨u,v,?_⟩
  have e := x.retrieved runs hr hl k
  by_cases h : x.triples k = []
  · rw [ite_eq_left h] at e ⊢
    simp only [reduced,e,and_self]
  · rw [ite_eq_right h] at e ⊢
    exact e

theorem functional (hx : Admissible x.input n κ w)
    (f : ℕ → ℕ → Instance → Ram.Store)
    (solve : ∀ N r y, Admissible y N r w → y.Rows (f N r y)) :
    x.answers (x.store (fun u : Job n => f (n+2) (κ+3) (x.paint u)) (f n κ x.input)) :=
  x.readback _ (fun u => solve _ _ _ (x.admissible hx u)) hx.lengthA (solve _ _ _ hx)

end BOne.Single
