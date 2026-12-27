import Candidate.WritePublic
namespace OnlineRTSP.Bit
open Stack

variable {I : Type} {A : I → Type} {X Y : Type}
structure Visit (l : ∀ i, List (A i)) where
  i : I
  prev : List (A i)
  a : A i
  rest : List (A i)
  eq : l i=prev++a::rest

variable {l : ∀ i, List (A i)} {showA : ∀ i, A i → X}

theorem Visit.mem (v : Visit l) : v.a ∈ l v.i := by rw [v.eq];simp
def Visit.point (v : Visit l) (f : ∀ i, A i → X) := f v.i v.a
def Visit.prefixValue (v : Visit l) (F : ∀ i, List (A i) → Y) := F v.i v.prev
def Visit.extension (v : Visit l) (F : ∀ i, List (A i) → Y) := F v.i (v.prev++[v.a])

variable [Codec X] [Codec Y] {n : I → Nat} {s : I → Expr}

def Display (n : I → Nat) (s : I → Expr) (l : ∀ i, List (A i)) (f : ∀ i, A i → X) :=
  Ready n s (fun i => (l i).map (f i))

theorem Display.values (h : Display n s l showA) :
    Ready n s (fun i => (l i).map (showA i)) := h

theorem Display.pull (h : Display n s l showA) {J : Type} (p : J → I) {z : J → Expr}
    (q : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Display (fun j => n (p j)) z (fun j => l (p j)) (fun j => showA (p j)) :=
  (h.values.reindex p).after q

theorem Visit.short (v : Visit l) (f : ∀ i, A i → X) :
    width (v.point f) ≤ width ((l v.i).map (f v.i)) :=
  width_mem (List.mem_map.mpr ⟨v.a,v.mem,rfl⟩)

theorem Visit.widthPrev (v : Visit l) (f : ∀ i, A i → X) :
    width (v.prev.map (f v.i)) ≤ width ((l v.i).map (f v.i)) := by
  rw [v.eq,List.map_append]
  have := width_append (v.prev.map (f v.i)) ((v.a::v.rest).map (f v.i))
  have := width_length ((v.a::v.rest).map (f v.i));omega

theorem Visit.steps (v : Visit l) : v.prev.length ≤ (l v.i).length := by
  rw [v.eq,List.length_append];omega

theorem visit_trace (l : ∀ i, List (A i)) (f : ∀ i, A i → X)
    (F : ∀ i, List (A i) → Y) (s : I → Expr)
    (i : I) (prev rest : List (A i)) (e : l i=prev++rest) :
    FoldRel (RelationAt Visit.i
      (fun j : Visit l => encode (j.point f,j.prefixValue F,s j.i))
      (fun j => encode (j.extension F,s j.i)) i)
      (encode (F i prev,s i)) ((rest.map (f i)).map encode)
      (encode (F i (l i),s i)) := by
  induction rest generalizing prev with
  | nil => rw [e,List.append_nil];exact .nil _
  | cons a rest ih =>
    exact .more ⟨⟨i,prev,a,rest,e⟩,rfl,rfl,rfl⟩ (ih (prev++[a]) (by simp [e]))

theorem Display.scan (h : Display n s l showA)
    (F : ∀ i, List (A i) → Y)
    (base : Ready n s (fun i => F i []))
    (size : Bounded (fun j : Visit l => n j.i) (fun j => width (j.prefixValue F)))
    (go : ∀ {z : Visit l → Expr},
      Ready (fun j => n j.i) z (fun j => j.point showA) →
      Ready (fun j => n j.i) z (fun j => j.prefixValue F) →
      Ready (fun j => n j.i) z (fun j => s j.i) →
      Ready (fun j => n j.i) z (fun j => j.extension F)) :
    Ready n s (fun i => F i (l i)) := by
  have src : Ready n s s := PT.id h.values.input
  let start := fun j : Visit l => (j.point showA,j.prefixValue F,s j.i)
  have bd : Bounded (fun j : Visit l => n j.i) (fun j => width (start j)) := by
    apply ((((h.values.reindex Visit.i).bound).plus
      (size.plus (src.reindex Visit.i).bound)).plus (Bounded.const _ 2)).le
    intro j;simp only [start,width_pair];have := j.short showA;omega
  have t := Ready.id (a:=start) bd
  have next := (go t.fst t.snd.fst t.snd.snd).pair t.snd.snd
  have p : Ready n s (fun i => (F i (l i),s i)) := by
    apply PT.fold (l:=fun i => ((l i).map (showA i)).map encode) h.values
      (base.pair src) Visit.i next
    exact fun i => visit_trace l showA F s i [] (l i) rfl
  exact p.fst

theorem Ready.pull {a : I → X} (h : Ready n s a) {J : Type} (p : J → I) {z : J → Expr}
    (q : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Ready (fun j => n (p j)) z (fun j => a (p j)) := (h.reindex p).after q

end OnlineRTSP.Bit
