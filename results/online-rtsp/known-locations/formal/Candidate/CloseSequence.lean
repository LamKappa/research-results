import Candidate.PendingOrder
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {rule : Ball V → List V × List V} {B : Rat}


theorem visit_fresh (c : Outstanding d pool se t o done left)
    (h : Geometry d pool o se s t K) (nd : H.Nodup) (loc : H ⊆ backbone d pool se t o) :
    (restOrder d se t done left H).Nodup := by
  unfold restOrder
  induction H with
  | nil => simp
  | cons x H ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨c.simple h (loc (.head _)),ih n (fun _ m => loc (.tail x m)),?_⟩
    intro y u z v e
    obtain ⟨k,i,m⟩ := List.mem_flatMap.mp v
    have s1 := ((c.jobs h (loc (.head _))).mp u).1
    have s2 := ((c.jobs h (loc (.tail x i))).mp m).1
    grind

theorem last_seen (c : Outstanding d pool se t o done left)
    (h : Geometry d pool o se s t K) (loc : H ⊆ backbone d pool se t o)
    (cover : activePoints d pool se t o done ⊆ H) :
    x ∈ restOrder d se t done left H ↔ x ∈ pool ∧ x ∉ done := by
  constructor
  · intro k;obtain ⟨i,m,v⟩ := List.mem_flatMap.mp k
    exact ((c.jobs h (loc m)).mp v).2
  · intro k
    have inc := cover ((h.todos done).2.2 _ k.1 k.2)
    exact List.mem_flatMap.mpr ⟨_,inc,(c.jobs h (loc inc)).mpr ⟨rfl,k⟩⟩

theorem complete_jobs (c : Outstanding d pool se t o done left)
    (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool) (good : done.Nodup)
    (nd : H.Nodup) (loc : H ⊆ backbone d pool se t o)
    (cover : activePoints d pool se t o done ⊆ H) :
    (done++restOrder d se t done left H).Perm pool := by
  have once := visit_fresh c h nd loc
  have s : (done++restOrder d se t done left H).Nodup := by
    refine List.nodup_append.mpr ⟨good,once,?_⟩
    intro x a y b eq
    exact ((last_seen c h loc cover).mp b).2 (eq ▸ a)
  apply (List.perm_ext_iff_of_nodup s h.nd).mpr
  intro z;rw [List.mem_append,last_seen c h loc cover];have := all z;grind

omit [DecidableEq V] in
theorem via_chunk (d : Space V) (x y z : V) (a b : List V) :
    via d x z (a++b) ≤ via d x y a+via d y z b := by
  have q := via_entry d (endpoint x a) z y b
  rw [via,List.append_assoc,length_join,via_exact]
  change length d x a+via d (endpoint x a) z b ≤ _
  grind

theorem close_chunk (d : Space V) (se : List (Ball V)) (t : Stage V)
    (done : List V) (left : V → List V) (x : V) :
    via d x x (jobsAt d se t done left x)=via d x x (collectLeft d se t left x) := by
  rw [jobsAt];split
  · rfl
  · rw [List.cons_append,List.nil_append,via_step,d.diag,Rat.zero_add]

theorem final_price (d : Space V) (se : List (Ball V)) (t : Stage V) (done : List V)
    (left : V → List V) (x y : V) (H : List V) :
    via d x y (restOrder d se t done left H) ≤ via d x y H+
      sumOn H (fun v => via d v v (collectLeft d se t left v)) := by
  induction H generalizing x with
  | nil => change via d x y [] ≤ via d x y []+0;grind
  | cons i l ih =>
    let g := jobsAt d se t done left i
    let z := restOrder d se t done left l
    let b := fun v => via d v v (collectLeft d se t left v)
    have part := via_chunk d x i y g z
    have k := via_entry d x i i g
    have eq : via d i i g=b i := close_chunk ..
    have p : via d i y z ≤ via d i y l+sumOn l b := ih i
    change via d x y (g++z) ≤ via d x y (i::l)+(b i+sumOn l b)
    rw [via_step];grind

end OnlineRTSP.Geo
