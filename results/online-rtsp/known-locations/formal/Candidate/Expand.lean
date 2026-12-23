import Candidate.Coincident

namespace OnlineRTSP
variable {n : Nat}

def homeBlock (d : Data n) (r : Calendar n) (t : Rat) : Log n :=
  let b := max t (depotDate d r)
  ⟨b,.go none⟩ :: serveTogether none b (cluster d none)

def restored (d : Data n) (r : Calendar n) (w : Log (size d)) : Log n :=
  explode d w ++ homeBlock d r (makespan (reduced d) w)

theorem homeBlock_spec {d : Data n} (hw : ZeroWork d) (r : Calendar n) (t : Rat) :
    let xs := realize (homeBlock d r t)
    ran d r ⟨none,t⟩ xs ∧ jobs xs = cluster d none ∧
    arrive d ⟨none,t⟩ xs = ⟨none,max t (depotDate d r)⟩ := by
  let b := max t (depotDate d r)
  have a : t ≤ b := by unfold b;grind
  have p : depotDate d r ≤ b := by unfold b;grind
  have E := (latest_le r (cluster d none) b).mp p
  have run : ran d r ⟨none,b⟩ (realize (serveTogether none b (cluster d none))) ∧
      arrive d ⟨none,b⟩ (realize (serveTogether none b (cluster d none))) = ⟨none,b⟩ := by
    by_cases k : cluster d none = []
    · rw [k];exact ⟨trivial,rfl⟩
    · exact together_spec hw _ _ Rat.le_refl k (fun _ h => cluster_zero d h) E.2
  simp only [homeBlock,realize,ran,allowed,next,jobs,arrive_cons,d.diag,Rat.add_zero,
    together_every]
  exact ⟨⟨a,trivial,run.1⟩,trivial,run.2⟩

theorem restored_spec {d : Data n} (hw : ZeroWork d) {r : Calendar n} {w : Log (size d)}
    (h : Good (reduced d) (grouped d r) w) :
    Good d r (restored d r w) ∧
    makespan d (restored d r w) = max (makespan (reduced d) w) (depotDate d r) := by
  obtain ⟨ok,last,full⟩ := h
  obtain ⟨a,b⟩ := expand_many hw w ok
  have eq : arrive d (start n) (realize (explode d w)) = ⟨none,makespan (reduced d) w⟩ := by
    simp only [expandPose,last] at b
    exact b
  obtain ⟨legal,acts,endpos⟩ := homeBlock_spec hw r (makespan (reduced d) w)
  unfold Good Feasible makespan elapsed restored
  rw [realize_append,ran_append,arrive_append,jobs_append,explode_jobs,eq,acts,endpos]
  exact ⟨⟨⟨a,legal⟩,rfl,unpack_full d full⟩,rfl⟩

theorem OPT_reduced_eq {d : Data n} (h : ZeroWork d) (r : Calendar n) :
    OPT d r = max (OPT (reduced d) (grouped d r)) (depotDate d r) := by
  obtain ⟨w,ok,eq⟩ := best_log (reduced d) (grouped d r)
  obtain ⟨leg,cost⟩ := restored_spec h ok
  have low := log_finish_lower leg
  rw [cost,eq] at low
  have old := OPT_reduced_le d r
  have late := depotDate_le d r
  grind

theorem uniform_records (l : Log n) (t : Rat) (h : ∀ e ∈ l, e.atTime = t) (s : Rat) :
    through s l = if t ≤ s then l else [] := by
  induction l with
  | nil => simp [through]
  | cons e es ih =>
    have a := h e (List.mem_cons_self ..)
    have b := ih (fun j hj => h j (.tail _ hj))
    rw [through,a,b]
    split <;> rfl

theorem explode_time (d : Data n) (a : Record (Act (size d))) :
    ∀ e ∈ explodeRecord d a, e.atTime = a.atTime := by
  rcases a with ⟨t,y⟩
  cases y with
  | go v => simp [explodeRecord]
  | job i => exact together_same _ _ _

theorem through_explode (d : Data n) (w : Log (size d)) (t : Rat) :
    through t (explode d w) = explode d (through t w) := by
  induction w with
  | nil => rfl
  | cons e rest ih =>
    rw [show explode d (e::rest) = explodeRecord d e ++ explode d rest from List.flatMap_cons]
    conv => rhs; rw [through]
    by_cases h : e.atTime ≤ t
    · have hit := uniform_records _ _ (explode_time d e) t
      simp only [h,ite_true] at hit
      rw [through_done _ _ hit, ih]
      simp [h,explode]
    · have nz : explodeRecord d e ≠ [] := by
        rcases e with ⟨u,y⟩
        cases y with
        | go x => simp [explodeRecord]
        | job j =>
          have live : centre d j ∈ cluster d (some j) := (mem_cluster ..).mpr (locate_centre ..)
          rw [explodeRecord]
          cases eq : cluster d (some j) with
          | nil => rw [eq] at live;contradiction
          | cons i xs => simp [serveTogether]
      have E := explode_time d e
      cases z : explodeRecord d e with
      | nil => contradiction
      | cons q qs =>
        rw [z] at E
        have eq := E q (List.mem_cons_self ..)
        simp [through,eq,h,explode]

theorem home_invisible (d : Data n) (r : Calendar n) (t u : Rat)
    (h : ¬ max t (depotDate d r) ≤ u) : through u (homeBlock d r t) = [] := by
  simp [homeBlock,through,h]

def expandPlay (d : Data n) (g : Calendar (size d) → Log (size d)) (r : Calendar n) :=
  restored d r (shortened (reduced d) (g (grouped d r)))

theorem expandPlay_knows (d : Data n) {g : Calendar (size d) → Log (size d)}
    (kg : Knows g) (ok : ∀ r, Valid r → Good (reduced d) r (g r)) :
    Knows (expandPlay d g) := by
  intro r s vr vs t same
  have kr := grouped_nonnegative d vr
  have ks := grouped_nonnegative d vs
  have agree := grouped_history d same
  let f := fun w => shortened (reduced d) (g (grouped d w))
  have prefixEq : through t (f r) = through t (f s) :=
    shortened_knows kg ok _ _ kr ks _ agree
  by_cases a : makespan (reduced d) (f r) ≤ t
  · have eq : f s = f r := shortened_stops kg ok _ _ kr ks _ agree a
    change through t (restored d r (f r)) = through t (restored d s (f s))
    rw [eq]
    unfold restored
    by_cases b : depotDate d r ≤ t
    · have x : depotDate d r = depotDate d s := latest_history same _ b
      simp only [homeBlock,x]
    · have c : ¬depotDate d s ≤ t := by
        intro u
        have xx : depotDate d s = depotDate d r := latest_history same.flip _ u
        grind
      rw [through_skip_tail _ _ _ (home_invisible _ _ _ _ (by grind)),
          through_skip_tail _ _ _ (home_invisible _ _ _ _ (by grind))]
  · have b : ¬ makespan (reduced d) (f s) ≤ t := by
      intro z
      have e : f r = f s := shortened_stops kg ok _ _ ks kr _ agree.flip z
      grind
    change through t (restored d r (f r)) = through t (restored d s (f s))
    unfold restored
    rw [through_skip_tail _ _ _ (home_invisible _ _ _ _ (by grind)),
        through_skip_tail _ _ _ (home_invisible _ _ _ _ (by grind)),
        through_explode,through_explode,prefixEq]

end OnlineRTSP
