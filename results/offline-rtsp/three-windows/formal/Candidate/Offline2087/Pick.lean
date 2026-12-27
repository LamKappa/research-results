import Candidate.Offline2087.Emit
import Candidate.Offline2087.Stages

/-! The same input tape drives generation, coverage checking, comparison
on the real unrounded schedule, and emission. No need to recognize the
correct guess by consulting a comparison tour. -/
namespace Offline2087
open OnlineRTSP OnlineRTSP.Stack OnlineRTSP.Bit
variable {n : Nat}

def complete (xs : List (Fin n)) :=
  decide (xs.length=n) && !((List.finRange n).any (fun v => !(decide (v ∈ xs))))

theorem cover_perm {A : Type} [DecidableEq A] (xs ys : List A) (nd : ys.Nodup)
    (length : xs.length=ys.length) (all : ∀ y ∈ ys, y ∈ xs) : xs.Perm ys := by
  induction ys generalizing xs with
  | nil =>
    exact (List.eq_nil_of_length_eq_zero length).symm ▸ (List.Perm.refl [])
  | cons y ys ih =>
    have m := all y (.head _)
    obtain ⟨k,l⟩ := List.nodup_cons.mp nd
    have e := (List.perm_cons_erase m).length_eq
    have t : (xs.erase y).length = ys.length := by simp only [List.length_cons] at e length;omega
    apply (List.perm_cons_erase m).trans
    apply List.Perm.cons
    apply ih _ l t
    intro a ha
    have hit := (List.perm_cons_erase m).mem_iff.mp (all a (.tail _ ha))
    exact (List.mem_cons.mp hit).resolve_left (by intro h;rw [h] at ha;exact k ha)

theorem complete_iff (xs : List (Fin n)) : complete xs = true ↔ Full xs := by
  have a (b : Bool) : (!b)=true ↔ b=false := by cases b <;> decide
  have c (b : Bool) : (¬b=false) ↔ b=true := by cases b <;> decide
  simp only [complete,Bool.and_eq_true,decide_eq_true_eq,a,List.any_eq_false,c]
  constructor
  · rintro ⟨len,all⟩
    exact cover_perm xs _ (List.nodup_finRange n) (by rw [len,List.length_finRange]) all
  · intro h
    exact ⟨h.length_eq.trans List.length_finRange,fun _ a => h.mem_iff.mpr a⟩

abbrev Menu := (i : Case) → List (List (Fin i.n))
def selectPlan (menu : Menu) : Algorithm := fun i =>
  cheapest (finish i.inp.d i.inp.r none 0) (backup i) ((menu i).filter complete)

theorem selected_valid (menu : Menu) (i : Case) : Full (selectPlan menu i) := by
  have p : selectPlan menu i ∈ backup i :: (menu i).filter complete := cheapest_mem ..
  rcases List.mem_cons.mp p with e|m
  · rw [e];exact (fallback_spec i.inp).1
  · exact (complete_iff _).mp (List.mem_filter.mp m).2

theorem selected_cost (menu : Menu) (i : Case) {xs : List (Fin i.n)}
    (h : xs ∈ backup i :: menu i) (full : Full xs) :
    (result (selectPlan menu) i).endTime ≤ finish i.inp.d i.inp.r none 0 xs := by
  apply cheapest_le (finish i.inp.d i.inp.r none 0) (backup i) ((menu i).filter complete)
  rcases List.mem_cons.mp h with e|m
  · rw [e];exact .head _
  · exact .tail _ (List.mem_filter.mpr ⟨m,(complete_iff _).mpr full⟩)

theorem selected_good (menu : Menu) (i : Case) {xs : List (Fin i.n)}
    (h : xs ∈ backup i :: menu i) (ok : Good i.inp (readOrder i.inp xs)) :
    Good i.inp (result (selectPlan menu) i) := by
  have f : Full xs := by
    change Full (readOrder i.inp xs).order
    rw [←ok.1.2.1]
    exact ok.1.1.2.2
  exact ⟨readOrder_valid i.inp (selected_valid menu i),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (selected_cost menu i h f) (by grind)) ok.2⟩

theorem end_clock (d : Data n) (r : Calendar n) (l : List (Fin n)) (s : Print.State n) :
    let p := l.foldl (Print.advance d r) s
    p.2.1+d.dist p.1 none = finish d r s.1 s.2.1 l := by
  induction l generalizing s with
  | nil => rfl
  | cons v vs ih =>
    exact ih (Print.advance d r s v)

theorem finish_fast : Apply Case.total source
    (fun i => finish i.inp.d i.inp.r none 0) := by
  intro J z p a ctx arg
  have h := input_fields.pull p ctx
  have t := Print.scan h arg
  have f := t.snd.fst.ratAdd (h.price
    (x:=fun j => (Print.run (p j).inp.d (p j).inp.r (a j)).1)
    (y:=fun _ => none) t.fst (t.const 0))
  exact (f.same (fun j => end_clock _ _ (a j) (Print.blank _))).calc

theorem check_fast : Apply Case.total source (fun i => @complete i.n) := by
  intro J z p a ctx arg
  have h := input_fields.pull p ctx
  have eq := arg.length.calc.eq h.dim.value.calc
  have f := display_clients h.dim.indices
  have t := f.any (fun j v => !(decide (v ∈ a j)))
    (fun v u => (v.member (arg.pull Visit.i u)).not)
  exact (eq.and t.not).calc

theorem select_fast {menu : Menu} (h : Calc Case.total source menu) : Fast (selectPlan menu) := by
  have valid := h.filter (fun i => @complete i.n)
    (fun a ctx => (check_fast Visit.i (fun j => j.a) ctx a).use)
  exact valid.cheapest backup_fast finish_fast

theorem close_menu {menu : Menu} (h : Calc Case.total source menu)
    (ok : ∀ i, ∃ xs ∈ backup i :: menu i, Good i.inp (readOrder i.inp xs)) :
    Certifies (selectPlan menu) := by
  apply certify (select_fast h)
  intro i
  obtain ⟨xs,m,b⟩ := ok i
  exact selected_good menu i m b

end Offline2087
