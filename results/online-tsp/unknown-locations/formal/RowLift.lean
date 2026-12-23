import Extract
namespace UnknownLocations.Lift
variable {X : Type} [DecidableEq X] {o : X} {d : X → X → Rat} {r : X → Rat}
    {A B : List X} {x y : X}
def code (o : X) (A : List X) (d : X → X → Rat) (r : X → Rat) (x : X) :=
  if x=o then depot else
    let s := o::A
    let j := s.idxOf x
    Job.mk j (r x) ((s.take j).map (d x))

def stream (o : X) (A : List X) (d : X → X → Rat) (r : X → Rat) :=
  A.map (code o A d r)

def back (o : X) (A : List X) (j : Job) := ((o::A)[j.id]?).getD o

theorem zer (o : X) (A : List X) (d : X → X → Rat) (r : X → Rat) :
    code o A d r o = depot := by simp [code]

theorem index (x : X) : (code o A d r x).id = (o::A).idxOf x := by
  by_cases e : x=o
  · subst x; simp [code,depot]
  · simp [code,e]

theorem lookup_index (h : x ∈ A) : A[A.idxOf x]? = some x := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h),List.getElem_idxOf]

theorem retrieve (h : x ∈ o::A) : back o A (code o A d r x) = x := by
  rw [back,index,lookup_index h]; rfl

theorem dated (n : (o::A).Nodup) (m : x ∈ A) : (code o A d r x).time = r x := by
  have ne : x ≠ o := fun e => (List.nodup_cons.mp n).1 (e ▸ m)
  simp [code,ne]

theorem prefix_index (h : x ∈ A) : (A ++ B).idxOf x = A.idxOf x := by
  induction A with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : a=x
    · subst x; simp
    · have := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      simp [List.idxOf_cons,e,this]

theorem old (h : x ∈ A) :
    code o (A++B) d r x = code o A d r x := by
  have hx : x ∈ o :: A := .tail _ h
  have e := prefix_index (B:=B) hx
  rw [List.cons_append] at e
  unfold code
  simp only [e]
  rw [← List.cons_append,List.take_append_of_le_length (Nat.le_of_lt (List.idxOf_lt_length_iff.mpr hx))]

theorem prefix_eq :
    stream o (A++B) d r = stream o A d r ++ B.map (code o (A++B) d r) := by
  unfold stream
  rw [List.map_append,List.map_congr_left (l:=A) (fun _ h => old (o:=o) (B:=B) (r:=r) (d:=d) h)]

theorem ids (n : (o::A).Nodup) :
    (stream o A d r).map Job.id = List.range' 1 A.length := by
  have t : ((o::A).map (code o A d r)).map Job.id = List.range (o::A).length := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    rw [List.getElem_map,List.getElem_map,index,n.idxOf_getElem,List.getElem_range]
  rw [List.map_cons,List.map_cons,List.length_cons,List.range_eq_range',List.range'_succ] at t
  exact (List.cons.inj t).2

theorem rows_aux {l : List Job} {s : Nat}
    (eq : l.map Job.id = List.range' s.succ l.length)
    (len : ∀ j ∈ l, j.row.length = j.id) : Rows s l := by
  induction l generalizing s with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.map_cons,List.length_cons,List.range'_succ] at eq
    exact .push (List.cons.inj eq).1 (len _ (.head _))
      (ih (List.cons.inj eq).2 (fun _ h => len _ (.tail _ h)))

theorem rows (n : (o::A).Nodup) : Rows 0 (stream o A d r) := by
  apply rows_aux
  · simpa only [stream,List.length_map] using ids (d:=d) (r:=r) n
  intro j h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have ne : x ≠ o := fun e => (List.nodup_cons.mp n).1 (e ▸ hx)
  have k := List.idxOf_lt_length_iff.mpr (show x ∈ o::A from .tail _ hx)
  simp only [code,ite_eq_right ne,List.length_map,List.length_take,Nat.min_eq_left (Nat.le_of_lt k)]

def Metric (o : X) (A : List X) (d : X → X → Rat) :=
  (∀ a ∈ o::A, d a a = 0) ∧
  (∀ a ∈ o::A, ∀ b ∈ o::A, d a b = d b a) ∧
  (∀ a ∈ o::A, ∀ b ∈ o::A, 0 ≤ d a b) ∧
  ∀ a ∈ o::A, ∀ b ∈ o::A, ∀ c ∈ o::A, d a c ≤ d a b + d b c

theorem read_later (h : x ∈ o::A) (lt : (o::A).idxOf x < (o::A).idxOf y) :
    dist (code o A d r x) (code o A d r y) = d y x := by
  have ne : y ≠ o := by intro e; subst y; simp at lt
  rw [dist,index,index,ite_eq_right (Nat.ne_of_lt lt),ite_eq_left lt]
  simp only [code,ite_eq_right ne,List.getElem?_map,List.getElem?_take,ite_eq_left lt,lookup_index h];rfl

theorem exact_dist (m : Metric o A d) (hx : x ∈ o::A) (hy : y ∈ o::A) :
    dist (code o A d r x) (code o A d r y) = d x y := by
  by_cases e : (o::A).idxOf x = (o::A).idxOf y
  · have eq := lookup_index hx
    rw [e,lookup_index hy] at eq
    cases Option.some.inj eq
    rw [m.1 _ hx]; simp [dist]
  by_cases b : (o::A).idxOf x < (o::A).idxOf y
  · exact (read_later hx b).trans (m.2.1 _ hy _ hx)
  rw [symm]
  exact read_later hy (by omega)

theorem valid (m : Metric o A d) (n : (o::A).Nodup)
    (nn : ∀ a ∈ A, 0 ≤ r a) (so : A.Pairwise (fun x y => r x ≤ r y)) :
    Calendar (stream o A d r) := by
  have get : ∀ j ∈ depot :: stream o A d r, ∃ x ∈ o :: A, j = code o A d r x := by
    intro j hj
    rcases List.mem_cons.mp hj with e|e
    · exact ⟨o,.head _,e.trans (zer ..).symm⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
    exact ⟨x,.tail _ hx,rfl⟩
  refine ⟨rows n,?_,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact so.imp_of_mem (fun ha hb h => by rw [dated n ha,dated n hb]; exact h)
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    rw [dated n hx]; exact nn x hx
  · intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := get _ hi
    obtain ⟨b,hb,rfl⟩ := get _ hj
    rw [exact_dist m ha hb]; exact m.2.2.1 _ ha _ hb
  · intro i hi j hj k hk
    obtain ⟨a,ha,rfl⟩ := get _ hi
    obtain ⟨b,hb,rfl⟩ := get _ hj
    obtain ⟨c,hc,rfl⟩ := get _ hk
    rw [exact_dist m ha hb,exact_dist m ha hc,exact_dist m hb hc]
    exact m.2.2.2 _ ha _ hb _ hc
end UnknownLocations.Lift
