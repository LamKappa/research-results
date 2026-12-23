import Candidate.Stop

namespace OnlineRTSP
variable {n : Nat}

def serveTogether (x : Site n) (t : Rat) : List (Fin n) → Log n
  | [] => []
  | i::is => ⟨t,.go (some i)⟩ :: ⟨t,.job i⟩ :: ⟨t,.go x⟩ :: serveTogether x t is

theorem together_every (x : Site n) (t : Rat) (l : List (Fin n)) :
    jobs (realize (serveTogether x t l)) = l := by
  induction l with
  | nil => rfl
  | cons i is ih => simp [serveTogether,realize,jobs,ih]

theorem together_length (x : Site n) (t : Rat) (l : List (Fin n)) :
    (serveTogether x t l).length = 3*l.length := by
  induction l with
  | nil => simp [serveTogether]
  | cons i is ih => simp only [serveTogether,List.length_cons];omega

theorem together_same (x : Site n) (t : Rat) (l : List (Fin n)) :
    ∀ z ∈ serveTogether x t l, z.atTime = t := by
  induction l with
  | nil => simp [serveTogether]
  | cons i is ih => simp [serveTogether];exact ih

theorem together_spec {d : Data n} (hz : ZeroWork d) (r : Calendar n) (x : Site n)
    {a t : Rat} (le : a ≤ t) {l : List (Fin n)} (nonempty : l ≠ [])
    (close : ∀ i ∈ l, d.dist (some i) x = 0) (ready : ∀ i ∈ l, r i ≤ t) :
    ran d r ⟨x,a⟩ (realize (serveTogether x t l)) ∧
    arrive d ⟨x,a⟩ (realize (serveTogether x t l)) = ⟨x,t⟩ := by
  induction l generalizing a with
  | nil => contradiction
  | cons i is ih =>
    have dx := close i (List.mem_cons_self ..)
    have dx' := (d.symm ..).trans dx
    have re := ready i (List.mem_cons_self ..)
    have tail : ran d r ⟨x,t⟩ (realize (serveTogether x t is)) ∧
        arrive d ⟨x,t⟩ (realize (serveTogether x t is)) = ⟨x,t⟩ := by
      by_cases no : is=[]
      · subst is;exact ⟨trivial,rfl⟩
      · exact ih Rat.le_refl no (fun j hj => close _ (.tail _ hj)) (fun j hj => ready _ (.tail _ hj))
    simp only [serveTogether,realize,ran,allowed,next,hz i,dx,dx',Rat.add_zero,arrive_cons]
    exact ⟨⟨le,trivial,Rat.le_refl,⟨trivial,re⟩,Rat.le_refl,trivial,tail.1⟩,tail.2⟩

def explodeRecord (d : Data n) : Record (Act (size d)) → Log n
  | ⟨b,.go x⟩ => [⟨b,.go (expandSite d x)⟩]
  | ⟨b,.job i⟩ => serveTogether (some (centre d i)) b (cluster d (some i))

def explode (d : Data n) (w : Log (size d)) : Log n := w.flatMap (explodeRecord d)

def expandPose (d : Data n) (p : Pose (size d)) : Pose n :=
  ⟨expandSite d p.site,p.now⟩

theorem expand_one {d : Data n} (hz : ZeroWork d) {r : Calendar n} {p : Pose (size d)}
    (e : Record (Act (size d))) (h : ran (reduced d) (grouped d r) p (realize [e])) :
    ran d r (expandPose d p) (realize (explodeRecord d e)) ∧
    arrive d (expandPose d p) (realize (explodeRecord d e)) =
      expandPose d (arrive (reduced d) p (realize [e])) := by
  rcases e with ⟨b,a⟩
  cases a with
  | go y => exact ⟨⟨h.1,trivial,trivial⟩,rfl⟩
  | job i =>
    have e := h.2.1
    change p.site = some i ∧ grouped d r i ≤ b at e
    have live : centre d i ∈ cluster d (some i) := (mem_cluster ..).mpr (locate_centre ..)
    have he := together_spec hz r (expandSite d (some i)) (a:=p.now) (t:=b) h.1
      (l:=cluster d (some i)) (by intro k;rw [k] at live;contradiction)
      (fun _ m => cluster_zero d m)
      (fun j m => Rat.le_trans (winner_ge d r ((mem_cluster ..).mp m)) e.2)
    simp only [expandPose,realize,arrive_cons,arrive_nil,next,e.1]
    change _ ∧ _ = (⟨expandSite d (some i),b+0⟩ : Pose n)
    rw [Rat.add_zero]
    exact he

theorem expand_many {d : Data n} (hz : ZeroWork d) {r : Calendar n} {p : Pose (size d)}
    (w : Log (size d)) (h : ran (reduced d) (grouped d r) p (realize w)) :
    ran d r (expandPose d p) (realize (explode d w)) ∧
    arrive d (expandPose d p) (realize (explode d w)) =
      expandPose d (arrive (reduced d) p (realize w)) := by
  induction w generalizing p with
  | nil => exact ⟨trivial,rfl⟩
  | cons e es ih =>
    rw [show e::es = [e]++es from rfl,realize_append,ran_append] at h
    obtain ⟨a,b⟩ := expand_one hz e h.1
    obtain ⟨u,v⟩ := ih h.2
    have split : explode d (e::es) = explodeRecord d e ++ explode d es := List.flatMap_cons
    rw [split,realize_append,ran_append,arrive_append,b]
    rw [show e::es = [e]++es from rfl,realize_append,arrive_append]
    exact ⟨⟨a,u⟩,v⟩

def unpackJobs (d : Data n) (js : List (Fin (size d))) : List (Fin n) :=
  js.flatMap (fun i => cluster d (some i))

theorem explode_jobs (d : Data n) (w : Log (size d)) :
    jobs (realize (explode d w)) = unpackJobs d (jobs (realize w)) := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    rw [show explode d (e::es) = explodeRecord d e ++ explode d es from List.flatMap_cons,
       realize_append,jobs_append,ih]
    rcases e with ⟨b,a⟩
    cases a with
    | go y => rfl
    | job i => rw [explodeRecord,together_every];rfl

theorem mem_unpack (d : Data n) {j : Fin n} {l : List (Fin (size d))} :
    j ∈ unpackJobs d l ↔ ∃ i ∈ l, locate d j = some i := by
  simp only [unpackJobs,List.mem_flatMap,mem_cluster]

theorem unpack_unique (d : Data n) {l : List (Fin (size d))} (nd : l.Nodup) :
    (unpackJobs d l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons i is ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    apply List.nodup_append.mpr
    refine ⟨cluster_unique d (some i),ih nd,?_⟩
    intro a ha b hb eq
    obtain ⟨k,m,e⟩ := (mem_unpack d).mp hb
    have l := (mem_cluster ..).mp ha
    grind

theorem unpack_full (d : Data n) {l : List (Fin (size d))} (h : Full l) :
    Full (unpackJobs d l ++ cluster d none) := by
  have nd : (unpackJobs d l ++ cluster d none).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨unpack_unique d h.once,cluster_unique d none,?_⟩
    intro a ha b hb eq
    obtain ⟨i,_,l⟩ := (mem_unpack d).mp ha
    have c := (mem_cluster ..).mp hb
    grind
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
  intro i
  refine ⟨fun _ => List.mem_finRange _, fun _ => ?_⟩
  rw [List.mem_append,mem_unpack,mem_cluster]
  cases locate d i with
  | some j => exact Or.inl ⟨j,h.cover j,rfl⟩
  | none => exact Or.inr rfl

end OnlineRTSP
