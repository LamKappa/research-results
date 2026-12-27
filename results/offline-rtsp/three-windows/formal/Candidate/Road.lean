import Candidate.EulerTour
namespace OnlineRTSP.Network
variable {V : Type}

structure Space (V : Type) where
  d : V → V → Rat
  diag : ∀ a, d a a=0
  symm : ∀ a b, d a b=d b a
  pos : ∀ a b, 0 ≤ d a b
  tri : ∀ a b c, d a c ≤ d a b+d b c

def geometry {n : Nat} (d : Data n) : Space (Site n) :=
  ⟨d.dist,d.diag,d.symm,d.nonneg,d.tri⟩

def fare (d : Space V) (e : Edge V) := d.d e.1 e.2
def length (d : Space V) (x : V) (xs : List V) := sumOn (moves x xs) (fare d)
def via (d : Space V) (x y : V) (xs : List V) := length d x (xs++[y])

theorem empty_length (d : Space V) (x : V) : length d x []=0 := rfl
theorem next_length (d : Space V) (x y : V) (xs : List V) :
    length d x (y::xs) = d.d x y + length d y xs := rfl

theorem length_join (d : Space V) (x : V) (a b : List V) :
    length d x (a++b)=length d x a+length d (endpoint x a) b := by
  rw [length,moves_join,sum_append];rfl

theorem via_exact (d : Space V) (x y : V) (xs : List V) :
    via d x y xs = length d x xs+d.d (endpoint x xs) y := by
  rw [via,length_join,next_length,empty_length,Rat.add_zero]

theorem via_nil (d : Space V) (x y : V) : via d x y []=d.d x y := by
  rw [via_exact,empty_length,endpoint,Rat.zero_add]

theorem via_step (d : Space V) (x y z : V) (xs : List V) :
    via d x y (z::xs)=d.d x z+via d z y xs := rfl

theorem via_entry (d : Space V) (x y z : V) (xs : List V) :
    via d x y xs ≤ d.d x z + via d z y xs := by
  cases xs with
  | nil => rw [via_nil,via_nil];exact d.tri ..
  | cons a l =>
    rw [via_step,via_step]
    have := d.tri x z a;grind

theorem via_subsequence (d : Space V) (x y : V) {l u : List V} (s : l.Sublist u) :
    via d x y l ≤ via d x y u := by
  induction s generalizing x with
  | slnil => exact Rat.le_refl
  | cons a p ih =>
    rw [via_step]
    exact Rat.le_trans (via_entry d x y a _) (Rat.add_le_add_left.mpr (ih a))
  | cons_cons a p ih =>
    rw [via_step,via_step]
    exact Rat.add_le_add_left.mpr (ih a)

theorem direct (d : Space V) (x : V) (xs : List V) :
    d.d x (endpoint x xs) ≤ length d x xs := by
  induction xs generalizing x with
  | nil => rw [endpoint,d.diag,empty_length];exact Rat.le_refl
  | cons i l ih =>
    rw [endpoint,next_length]
    exact Rat.le_trans (d.tri ..) (Rat.add_le_add_left.mpr (ih i))

theorem distance_bound (d : Space V) {x : V} {xs : List V} (y : V) (m : y ∈ x::xs) :
    d.d x y+d.d y (endpoint x xs) ≤ length d x xs := by
  induction xs generalizing x with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    rw [endpoint,d.diag,empty_length];grind
  | cons i l ih =>
    rcases List.mem_cons.mp m with rfl|m
    · rw [d.diag,Rat.zero_add];exact direct ..
    have k := ih m
    have w := d.tri x i y
    rw [next_length,endpoint]
    grind

theorem moves_local {vs : List V} {x : V} {xs : List V}
    (root : x ∈ vs) (all : xs ⊆ vs) : Local vs (moves x xs) := by
  induction xs generalizing x with
  | nil => intro e m;contradiction
  | cons a l ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨root,all (.head _)⟩
    · exact ih (all (.head _)) (fun i v => all (.tail _ v)) e m

theorem unchanged (c : V → Bool) {x : V} {xs : List V} (h : ConstantOn c (moves x xs)) :
    c (endpoint x xs)=c x ∧ ∀ i ∈ x::xs, c i=c x := by
  induction xs generalizing x with
  | nil => simp [endpoint]
  | cons a l ih =>
    have e : c x=c a := h _ (.head _)
    have ⟨p,q⟩ := ih (x:=a) (fun _ m => h _ (.tail _ m))
    refine ⟨p.trans e.symm,?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    · exact (q i m).trans e.symm

theorem moves_cover {vs : List V} {x y : V} {xs : List V} (walk : Walks vs x y xs) :
    Covers vs [y] (moves x xs) := by
  intro c wound h i m
  have ⟨e,f⟩ := unchanged c h
  rw [walk.ends] at e
  exact (f i (walk.includes i m)).trans (e.symm.trans (wound _ (.head _)))

variable [DecidableEq V]

theorem tree_below_path (d : Space V) {vs : List V} {x y : V} {xs : List V}
    (nd : vs.Nodup) (a : x ∈ vs) (b : y ∈ vs) (w : Walks vs x y xs) :
    sumOn (spanning vs y (fare d)) (fare d) ≤ length d x xs :=
  tree_minimal (.head _) (by simpa) nd (moves_local a (fun _ h => w.inside _ h))
    (moves_cover w) (fun _ _ => d.pos ..)

def recordFirst : List V → List V → List V
  | _,[] => []
  | targets,x::xs =>
    if x ∈ targets then x::recordFirst (targets.erase x) xs else recordFirst targets xs

theorem first_record {targets : List V} (nd : targets.Nodup) (l : List V) :
    (recordFirst targets l).Sublist l ∧ (recordFirst targets l).Nodup ∧
    ∀ y, y ∈ recordFirst targets l ↔ y ∈ targets ∧ y ∈ l := by
  induction l generalizing targets with
  | nil => simp [recordFirst]
  | cons x xs ih =>
    rw [recordFirst];split
    · rename_i m
      obtain ⟨sub,n,c⟩ := ih (nd.erase x)
      have p := List.perm_cons_erase m
      have no := (List.nodup_cons.mp (p.nodup_iff.mp nd)).1
      refine ⟨.cons_cons _ sub,List.nodup_cons.mpr ⟨fun u => no ((c x).mp u).1,n⟩,?_⟩
      intro y
      have z := p.mem_iff (a:=y)
      rw [List.mem_cons,c,List.mem_cons]
      rw [List.mem_cons] at z
      grind
    · rename_i m
      obtain ⟨s,n,c⟩ := ih nd
      refine ⟨.cons _ s,n,?_⟩
      intro y;rw [c,List.mem_cons];grind

theorem record_route (d : Space V) {targets : List V} (x y : V)
    {l : List V} (nd : targets.Nodup) (cover : targets ⊆ l) (endAt : endpoint x l=y) :
    (recordFirst targets l).Perm targets ∧ via d x y (recordFirst targets l) ≤ length d x l := by
  obtain ⟨s,n,e⟩ := first_record nd l
  constructor
  · exact (List.perm_ext_iff_of_nodup n nd).mpr (fun i =>
      ⟨fun h => ((e i).mp h).1,fun m => (e i).mpr ⟨m,cover m⟩⟩)
  · have h := via_subsequence d x y s
    rw [via_exact d x y l,endAt,d.diag,Rat.add_zero] at h
    exact h

end OnlineRTSP.Network
