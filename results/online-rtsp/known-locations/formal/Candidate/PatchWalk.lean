import Candidate.GeometryMachine
namespace OnlineRTSP.Network
open Join
variable {V : Type} {l g k : Graph V} {c : V → Bool}

theorem flips_add (g k : Graph V) (c : V → Bool) :
    flips c (g++k)=(flips c g ^^ flips c k) := toggle_join .. 

theorem flips_at (e : Edge V) (g : Graph V) (c : V → Bool) :
    flips c (e::g)=((c e.1 ^^ c e.2) ^^ flips c g) := rfl

theorem flips_label (l : Graph V) (c u : V → Bool) :
    flips (fun i => c i ^^ u i) l=(flips c l ^^ flips u l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [flips_at,flips_at,flips_at,ih]
    have z : ∀ a b c d e f : Bool,
        (((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f))=(((a ^^ c) ^^ e) ^^ ((b ^^ d) ^^ f)) := by decide
    exact z ..

theorem flips_flat (h : ConstantOn c g) : flips c g=false := by
  apply toggle_all_false
  intro e m;rw [h e m];simp

theorem payPatch (g k : Graph V)
    (req : ∀ c, ConstantOn c k → flips c g=false) :
    ∃ a, a.Sublist k ∧ ∀ c, flips c (g++a)=false := by
  induction k generalizing g with
  | nil =>
    exact ⟨[],.slnil,fun c => by rw [List.append_nil];exact req c (by intro i m;contradiction)⟩
  | cons e k ih =>
    by_cases sub : ∀ c, ConstantOn c k → flips c g=false
    · obtain ⟨a,v,f⟩ := ih g sub
      exact ⟨a,.cons _ v,f⟩
    · have need : ∃ w, ConstantOn w k ∧ flips w g=true := by
        apply Classical.byContradiction
        intro never;apply sub
        exact fun c h => Bool.eq_false_iff.mpr fun u => never ⟨c,h,u⟩
      obtain ⟨w,s,z⟩ := need
      have full (c : V → Bool) (h : ConstantOn c k) (eq : c e.1=c e.2) :
          flips c g=false := by
        apply req c;intro i m
        rcases List.mem_cons.mp m with rfl|a
        · exact eq
        · exact h i a
      have cut : w e.1≠w e.2 := by intro eq;have := full w s eq;grind
      have next (c : V → Bool) (h : ConstantOn c k) : flips c (g++[e])=false := by
        rw [flips_add,flips_at]
        change (flips c g ^^ ((c e.1 ^^ c e.2) ^^ false))=false
        by_cases split : c e.1=c e.2
        · rw [full c h split,split];simp
        · have same : ConstantOn (fun x => c x ^^ w x) k := by
            intro i m;dsimp only;rw [h i m,s i m]
          have paired : ∀ a b c d : Bool, a≠b → c≠d → (a ^^ c)=(b ^^ d) := by decide
          have r := full _ same (paired _ _ _ _ split cut)
          rw [flips_label,z] at r
          exact (show ∀ a b z : Bool, a≠b → (z ^^ true)=false →
            (z ^^ ((a ^^ b) ^^ false))=false by decide) _ _ _ split r
      obtain ⟨a,v,f⟩ := ih _ next
      refine ⟨e::a,.cons_cons _ v,fun c => ?_⟩
      have y := f c
      rw [List.append_assoc] at y;exact y

theorem sub_cost {A : Type} {p q : List A} (w : A → Rat) (nn : ∀ i, 0 ≤ w i)
    (h : p.Sublist q) : sumOn p w ≤ sumOn q w := by
  induction h with
  | slnil => exact Rat.le_refl
  | @cons p q x _ ih =>
    change sumOn p w ≤ w x+sumOn q w
    have := nn x;grind
  | @cons_cons p q x _ ih =>
    change w x+sumOn p w ≤ w x+sumOn q w;grind

theorem constant_join (c : V → Bool) (g k : Graph V) :
    ConstantOn c (g++k) ↔ ConstantOn c g ∧ ConstantOn c k := by
  unfold ConstantOn;simp only [List.mem_append];grind

theorem patch_closed [DecidableEq V] (d : Space V) {targets : List V} {x : V}
    (conn : Covers targets [x] (g++k)) (par : ∀ c, ConstantOn c k → flips c g=false) :
    ∃ path, endpoint x path=x ∧ targets ⊆ x::path ∧
      length d x path ≤ sumOn g (fare d) + 2*sumOn k (fare d) := by
  obtain ⟨copies,small,reset⟩ := payPatch (g++k) k (fun c h => by
    rw [flips_add,par c h,flips_flat h];rfl)
  have p : even (g++k++copies) := fun i => by rw [←odd_at];apply reset
  have z := runs_trace (even_loop x p) (Nat.le_refl _)
  let a := trace (g++k++copies).length x (g++k++copies)
  let hit := fun i => decide (i ∈ x::a.way)
  have roots : ∀ i ∈ [x], hit i=true := by simp [hit]
  have const : ConstantOn hit (g++k++copies) := by
    intro e m
    rcases z.support e m with left|⟨u,v⟩
    · have u : e.1 ∉ x::a.way := fun w => z.spent _ w e left (.inl rfl)
      have v : e.2 ∉ x::a.way := fun w => z.spent _ w e left (.inr rfl)
      exact (decide_eq_false u).trans (decide_eq_false v).symm
    · exact (decide_eq_true u).trans (decide_eq_true v).symm
  have ok := conn hit roots ((constant_join ..).mp const).1
  refine ⟨a.way,z.finish,fun i m => of_decide_eq_true (ok i m),?_⟩
  have cost := z.payment (fare d) d.symm
  rw [sum_append,sum_append] at cost
  change _=length d x a.way+sumOn a.left (fare d) at cost
  have := nn_sum (l:=a.left) (f:=fare d) (fun _ _ => d.pos ..)
  have := sub_cost (fare d) (fun _ => d.pos ..) small
  grind

end OnlineRTSP.Network
