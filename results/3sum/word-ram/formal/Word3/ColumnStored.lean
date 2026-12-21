import Word3.Columns

/-!
Address agreement between a succession of corrected monomial outputs
and the decoder. This statement does not assume a total array on all
original rows. The stale cells of nonrepresentative rows are arbitrary.
-/
namespace Word3.Columns
open Word3.Ram

variable {p h n d b off K col : ℕ} [NeZero p] {x : Instance}
    {m : Store} {rep : Fin x.c → Fin x.c}

abbrev Value (p h D : ℕ) := Job D → ℤ → Rank.Dig p h → ℤ

def Corrected (x : Instance) (rep : Fin x.c → Fin x.c)
    (F : Value p h (d+1)) (job : Job (d+1)) (site : ℕ) (m : Store) : Prop :=
  ∀ j, rep j = j → ∀ E, m (site+cellID j E) = F job (x.C j) E

def Stored (x : Instance) (K : ℕ) (rep : Fin x.c → Fin x.c)
    (F : Value p h (d+1)) (col : ℕ) (m : Store) : Prop :=
  ∀ t (ht : t < (schedule (d+1) K).length),
    Corrected x rep F (schedule (d+1) K)[t] (col+t*cellCount p h x.c) m

theorem Stored.stripe {F : Value p h (d+1)} (hr : Reps x rep)
    (hs : Stored x K rep F col m) (j : Fin x.c) (E : Rank.Dig p h) :
    Stripe m col (cellCount p h x.c) (cellID (rep j) E)
      (entriesOf (tabulate K (fun job => F job (x.C j) E))) := by
  rw [tabulate_flat]
  intro t ht
  rw [List.getElem_map]
  have hg := hs t (by simpa only [List.length_map] using ht) (rep j) (hr.idem j) E
  rwa [hr.same] at hg

theorem Stored.present {F : Value p h (d+1)} {R : Cells x p h}
    (hr : Reps x rep) (hs : Stored x K rep F col m)
    (he : ∀ j E, tabulate K (fun job => F job (x.C j) E) = Cell.required x d b off K (R j E)) :
    Present m col x b off d K rep R := by
  intro j E
  rw [←he j E]
  exact hs.stripe hr j E

end Word3.Columns
