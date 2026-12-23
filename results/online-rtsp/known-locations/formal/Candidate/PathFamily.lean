import Candidate.ThinPath
namespace OnlineRTSP.Branch
open Network

abbrev Family (V : Type) := List (V × List V)
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable {a b l : List V}

variable {hi : List V} {F : Family V}


def carried (F : Family V) := F.flatMap (fun p => moves p.1 p.2)
def admissible (vs : List V) (F : Family V) : Prop :=
  ∀ a ∈ F, a.1 ∈ vs ∧ a.2 ⊆ vs

def Answers (F : Family V) (roots targets : List V) :=
  ∀ y ∈ targets, y ∈ roots ∨ ∃ a ∈ F, a.1 ∈ roots ∧ y ∈ a.2

structure Reference (vs roots late hi : List V) (F : Family V) : Prop where
  loc : admissible vs F
  full : Answers F roots vs
  strong : Answers F late hi

theorem path_law {c : V → Bool} (chain : Closed (moves x l) c) (start : c x=true) :
    c (endpoint x l)=true ∧ ∀ v ∈ l, c v=true := by
  induction l generalizing x with
  | nil => exact ⟨start,by simp⟩
  | cons y l ih =>
    have e : c y=true := chain _ (.head _) start
    have ⟨i,k⟩ := ih (x:=y) (fun a m => chain a (.tail _ m)) e
    exact ⟨i,by rw [List.forall_mem_cons];exact ⟨e,k⟩⟩

theorem Answers.delivers (h : Answers F roots targets) : Delivers (carried F) roots targets := by
  intro y m
  rcases h y m with r|⟨a,q,z,r⟩
  · exact own _ r
  · intro f t c
    have d : Closed (moves a.1 a.2) f := fun i e => c i (List.mem_flatMap.mpr ⟨a,q,e⟩)
    exact (path_law d (t _ z)).2 y r

theorem admissible.local_edges (t : admissible vs F) : Local vs (carried F) := by
  intro e m;obtain ⟨p,n,a⟩ := List.mem_flatMap.mp m
  exact moves_local (t _ n).1 (t _ n).2 _ a

theorem assignment_cost (F : Family V) (w : Edge V → Rat) :
    sumOn (carried F) w=sumOn F (fun p => flight w p.1 p.2) := sum_flat ..

variable [DecidableEq V]

def laterOnly (late hi : List V) (F : Family V) :=
  (F.filter (fun a => decide (a.1 ∈ late))).map (fun p =>
    (p.1,p.2.filter (fun x => decide (x ∈ hi))))

theorem later_in (inc : late ⊆ hi) (F : Family V) :
    admissible hi (laterOnly late hi F) := by
  intro z m
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
  exact ⟨inc (of_decide_eq_true (List.mem_filter.mp k).2),
    fun _ j => of_decide_eq_true (List.mem_filter.mp j).2⟩

theorem Answers.later (h : Answers F late hi) : Answers (laterOnly late hi F) late hi := by
  intro y m;rcases h y m with r|⟨a,q,z,r⟩
  · exact .inl r
  · exact .inr ⟨_,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨q,decide_eq_true z⟩,rfl⟩,
      z,List.mem_filter.mpr ⟨r,decide_eq_true m⟩⟩

theorem trim_cost (nd : vs.Nodup) (cost : Nonnegative vs w) (loc : admissible vs F)
    (late hi : List V) :
    sumOn (carried (laterOnly late hi F)) (spanCost vs w) ≤ sumOn (carried F) w := by
  rw [assignment_cost,assignment_cost,laterOnly,sum_map,Join.sum_mask,Join.bill]
  apply sumOn_mono
  intro p m;obtain ⟨a,b⟩ := loc _ m
  unfold Join.chooseOn;split
  · exact transfer_path nd cost a b _
  · exact flight_nn cost a b

end OnlineRTSP.Branch
