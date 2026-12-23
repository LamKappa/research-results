import Candidate.FullDirection
namespace OnlineRTSP.Route
open Network

variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}


def attach (p : Leg V) : Series V → List (Series V)
  | [] => [[p]]
  | q::v =>
    (p::q::v)::(if p.1=q.1 then [glue p q::v] else [])

def mixes : Nat → Series V → Series V → List (Series V)
  | _,[],[] => [[]]
  | 0,_,_ => []
  | j+1,p::u,[] => (mixes j u []).flatMap (attach p)
  | j+1,[],p::v => (mixes j [] v).flatMap (attach p)
  | j+1,p::u,q::v =>
      (mixes j u (q::v)).flatMap (attach p) ++
      (mixes j (p::u) v).flatMap (attach q)

theorem attach_one (p : Leg V) (l : Series V) : p::l ∈ attach p l := by
  cases l <;> exact .head _

theorem attach_two {p q : Leg V} (l : Series V) (e : p.1=q.1) :
    glue p q::l ∈ attach p (q::l) := by
  rw [attach,ite_eq_left e];exact .tail _ (.head _)

theorem Weave.arise (h : Weave u v w e) {k : Nat} (le : u.length+v.length ≤ k) :
    w ∈ mixes k u v := by
  induction h generalizing k with
  | empty => rw [mixes];exact .head _
  | @left u v w _ p _ ih =>
    cases k with
    | zero => simp at le
    | succ k =>
      have t := ih (k:=k) (by simp only [List.length_cons] at le;omega)
      have mem : p::w ∈ (mixes k u v).flatMap (attach p) :=
        List.mem_flatMap.mpr ⟨w,t,attach_one ..⟩
      cases v
      · exact mem
      · exact List.mem_append_left _ mem
  | @right u v w _ p _ ih =>
    cases k with
    | zero => simp at le
    | succ k =>
      have t := ih (k:=k) (by simp only [List.length_cons] at le;omega)
      have mem : p::w ∈ (mixes k u v).flatMap (attach p) :=
        List.mem_flatMap.mpr ⟨w,t,attach_one ..⟩
      cases u
      · exact mem
      · exact List.mem_append_right _ mem
  | @joinL u v w _ p q c _ ih =>
    cases k with
    | zero => simp at le
    | succ k =>
      have t := ih (k:=k) (by simp only [List.length_cons] at le;omega)
      have mem : glue p q::w ∈ (mixes k u v).flatMap (attach p) :=
        List.mem_flatMap.mpr ⟨_,t,attach_two w c⟩
      cases v
      · exact mem
      · exact List.mem_append_left _ mem
  | @joinR u v w _ p q c _ ih =>
    cases k with
    | zero => simp at le
    | succ k =>
      have t := ih (k:=k) (by simp only [List.length_cons] at le;omega)
      have mem : glue p q::w ∈ (mixes k u v).flatMap (attach p) :=
        List.mem_flatMap.mpr ⟨_,t,attach_two w c⟩
      cases u
      · exact mem
      · exact List.mem_append_right _ mem

theorem attach_exists {p : Leg V} (h : Weave u v w e)
    (m : a ∈ attach p w) : ∃ g, Weave (p::u) v a g := by
  cases w with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,h.left _⟩
  | cons q w =>
    rw [attach] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,h.left _⟩
    · split at m
      · obtain rfl := List.mem_singleton.mp m
        exact ⟨_,Weave.joinL (by assumption) h⟩
      · contradiction

theorem mixes_sound (m : w ∈ mixes k u v) : ∃ g, Weave u v w g := by
  induction k generalizing u v w with
  | zero =>
    cases u <;> cases v <;> rw [mixes] at m <;> first | contradiction | skip
    obtain rfl := List.mem_singleton.mp m;exact ⟨_,.empty⟩
  | succ k ih =>
    have left {p : Leg V} {u v w : Series V}
        (m : w ∈ (mixes k u v).flatMap (attach p)) : ∃ g, Weave (p::u) v w g := by
      obtain ⟨a,j,t⟩ := List.mem_flatMap.mp m
      obtain ⟨g,z⟩ := ih j
      exact attach_exists z t
    have right {q : Leg V} {u v w : Series V}
        (m : w ∈ (mixes k u v).flatMap (attach q)) : ∃ g, Weave u (q::v) w g := by
      obtain ⟨a,j,t⟩ := List.mem_flatMap.mp m
      obtain ⟨g,z⟩ := ih j
      obtain ⟨f,w⟩ := attach_exists z.swap t
      exact ⟨f,w.swap⟩
    match u,v with
    | [],[] =>
      rw [mixes] at m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨_,.empty⟩
    | _::_,[] => exact left m
    | [],_::_ => exact right m
    | _::_,_::_ => exact (List.mem_append.mp m).elim left right

def merge (k : Nat) (x y : Plan V) : List (Plan V) :=
  (mixes k x.1 y.1).map (fun w => (w,x.2++y.2))

def combine (k : Nat) (x y : List (Plan V)) : List (Plan V) :=
  x.flatMap (fun u => y.flatMap (merge k u))

def Sound (P : Rules V) (X : List V) (l : List (Plan V)) := ∀ t ∈ l, Legal P X t

theorem sound_combine {a b : List (Plan V)} (left : Sound P X a) (right : Sound P Y b)
    (cover : (X++Y).Perm Z) (k : Nat) : Sound P Z (combine k a b) := by
  intro t m
  obtain ⟨x,h,j⟩ := List.mem_flatMap.mp m
  obtain ⟨y,i,q⟩ := List.mem_flatMap.mp j
  obtain ⟨w,z,rfl⟩ := List.mem_map.mp q
  obtain ⟨_,weave⟩ := mixes_sound z
  exact Legal.join (left _ h) (right _ i) cover weave

end OnlineRTSP.Route
